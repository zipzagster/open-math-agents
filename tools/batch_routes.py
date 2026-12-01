"""Reuse file routing derived from immutable merge commits in trusted shard artifacts."""

from pathlib import Path
import re
import sys
import zlib


OID = re.compile(rb"[0-9a-f]{40}")
FILE = re.compile(rb"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")
PR = re.compile(rb"[1-9][0-9]*")


def routes(source, publishing, shard, shards):
    paths = {}
    for line in source:
        # The worker can be appending to meta.tsv while its artifact is made.
        if not line.endswith(b"\n"):
            continue
        fields = line[:-1].split(b"\t")
        if publishing:
            if len(fields) != 6 or fields[3] != b"1" or fields[5] != b"1":
                continue
            merge, head, path = fields[0], fields[1], fields[4]
        else:
            if len(fields) != 3:
                continue
            merge, head, path = fields
        if not (OID.fullmatch(merge) and OID.fullmatch(head) and FILE.fullmatch(path)):
            continue
        pair = merge, head
        if paths.setdefault(pair, path) != path:
            paths[pair] = None
    for (merge, head), path in paths.items():
        if path is None:
            continue
        owner = zlib.crc32(path) % shards
        if publishing and owner == shard:
            yield b"\t".join((merge, head, path)) + b"\n"
        elif not publishing and (shard < 0 or owner != shard):
            yield b"\t".join((merge, head)) + b"\n"


def exact_routes(source):
    paths = {}
    for line in source:
        fields = line.rstrip(b"\n").split(b"\t")
        if not line.endswith(b"\n") or len(fields) != 4:
            continue
        pr, head, merge, path = fields
        if not (PR.fullmatch(pr) and OID.fullmatch(head) and OID.fullmatch(merge)):
            continue
        if not (path in (b"-", b"#" + pr) or FILE.fullmatch(path)):
            continue
        revision = pr, head, merge
        if paths.setdefault(revision, path) != path:
            paths[revision] = None
    return {revision: path for revision, path in paths.items() if path is not None}


def publish_exact(open_path, meta_path):
    details = {}
    with open(meta_path, "rb") as metadata:
        for line in metadata:
            merge, head, _, count, path, touches = line.rstrip(b"\n").split(b"\t")
            details[(merge, head)] = count, path, touches
    with open(open_path, "rb") as snapshot:
        for pr, head, merge in (line.split() for line in snapshot):
            if (merge, head) not in details:
                continue
            count, path, touches = details[(merge, head)]
            if touches == b"0":
                path = b"-"
            elif count != b"1":
                path = b"#" + pr
            elif not FILE.fullmatch(path):
                continue
            yield b"\t".join((pr, head, merge, path)) + b"\n"


if __name__ == "__main__":
    mode, source, target, *extra = sys.argv[1:]
    if mode == "publish-exact":
        for line in publish_exact(source, target):
            sys.stdout.buffer.write(line)
        sys.exit()
    target = Path(target)
    temporary = target.with_suffix(".tmp")
    with open(source, "rb") as records, temporary.open("wb") as out:
        if mode in ("load", "publish"):
            shard, shards = map(int, extra)
            if not 0 <= shard < shards:
                sys.exit(2)
            out.writelines(routes(records, mode == "publish", shard, shards))
        elif mode == "known":
            out.writelines(routes(records, False, -1, 1))
        elif mode in ("load-exact", "filter-exact"):
            exact = exact_routes(records)
            if mode == "load-exact":
                shard, shards = map(int, extra)
                for revision, path in exact.items():
                    if path == b"-" or zlib.crc32(path) % shards != shard:
                        out.write(b"\t".join(revision) + b"\n")
            else:
                snapshot, = extra
                with open(snapshot, "rb") as live:
                    for line in live:
                        revision = tuple(line.split())
                        if revision in exact:
                            out.write(b"\t".join((*revision, exact[revision])) + b"\n")
        else:
            sys.exit(2)
    temporary.replace(target)
