#!/usr/bin/env python3
"""The listing of tools/proposal_vote.py (every open proposal, write-up and physics proposal, all pages), against a
mocked GitHub API. No network. Run: python3 -I tests/test_proposal_vote.py"""
import os
import sys
import unittest
import urllib.parse
from pathlib import Path
from unittest import mock

os.environ.setdefault("REPO", "o/r")
os.environ["PHYSICS_PROPOSALS"] = "1"
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import proposal_vote as pv  # noqa: E402


def pr(n, title):
    return {"number": n, "title": title}


class FakeSearch:
    """Search answers paged by per_page/page, per phrase; optional failures per (phrase, page)."""

    def __init__(self, by_phrase, fail=None):
        self.by_phrase, self.fail, self.calls = by_phrase, dict(fail or {}), []

    def __call__(self, path, method="GET", fields=None, paginate=False):
        self.calls.append(path)
        assert path.startswith("search/issues?"), path
        qs = urllib.parse.parse_qs(path.split("?", 1)[1])
        q, per, page = qs["q"][0], int(qs["per_page"][0]), int(qs["page"][0])
        phrase = q.split('in:title "', 1)[1].rstrip('"')
        if self.fail.get((phrase, page), 0) > 0:
            self.fail[(phrase, page)] -= 1
            raise RuntimeError("403 secondary rate limit")
        rows = self.by_phrase.get(phrase, [])
        return {"items": rows[(page - 1) * per: page * per]}


class OpenPrs(unittest.TestCase):
    def setUp(self):
        p = mock.patch.object(pv.time, "sleep")
        p.start()
        self.addCleanup(p.stop)

    def test_all_pages_are_read(self):
        rows = [pr(n, f"Problem proposal: p{n}") for n in range(1, 251)]
        fake = FakeSearch({"problem proposal": rows})
        with mock.patch.object(pv, "api", fake):
            got = pv.open_prs("problem proposal")
        self.assertEqual([i["number"] for i in got], list(range(1, 251)))  # 250 > the old single page of 50
        self.assertEqual(len(fake.calls), 3)

    def test_full_last_page_asks_once_more_then_stops(self):
        fake = FakeSearch({"write-up": [pr(n, f"Write-up: w{n}") for n in range(100)]})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual(len(pv.open_prs("write-up")), 100)
        self.assertEqual(len(fake.calls), 2)

    def test_failed_page_is_retried(self):
        fake = FakeSearch({"physics proposal": [pr(1, "Physics proposal: x")]}, fail={("physics proposal", 1): 2})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual([i["number"] for i in pv.open_prs("physics proposal")], [1])

    def test_page_failing_three_times_keeps_what_was_read(self):
        rows = [pr(n, f"Problem proposal: p{n}") for n in range(150)]
        fake = FakeSearch({"problem proposal": rows}, fail={("problem proposal", 2): 3})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual(len(pv.open_prs("problem proposal")), 100)

    def test_main_processes_every_kind_past_fifty(self):
        fake = FakeSearch({
            "problem proposal": [pr(n, f"Problem proposal: p{n}") for n in range(1, 121)] + [pr(999, "Re: problem proposal")],
            "write-up": [pr(500, "Write-up: w")],
            "physics proposal": [pr(n, f"Physics proposal: q{n}") for n in range(600, 660)],
        })
        done = []
        with mock.patch.object(pv, "api", fake), mock.patch.object(pv, "process", lambda n, kind: done.append((n, kind))):
            pv.main()
        kinds = {}
        for n, kind in done:
            kinds.setdefault(kind, []).append(n)
        self.assertEqual(len(kinds["proposal"]), 120)  # title prefix filter drops #999
        self.assertNotIn(999, kinds["proposal"])
        self.assertEqual(kinds["writeup"], [500])
        self.assertEqual(len(kinds["physics"]), 60)


if __name__ == "__main__":
    unittest.main(verbosity=1)
