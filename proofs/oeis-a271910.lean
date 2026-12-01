import OMAStatements.S_oeis_a271910

namespace OMA.R_oeis_a271910_R1

open OMA.S_oeis_a271910

private def Grid (n k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range n ×ˢ Finset.range k

private noncomputable def spans (n h : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((Grid n (h+1)).powersetCard 3).filter fun s =>
    IsIsosceles s ∧ (∃ p ∈ s, p.2 = 0) ∧ ∃ p ∈ s, p.2 = h

private def Flat (n h : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  ∃ x l r : ℕ, x < n ∧ l < n ∧ r < n ∧ l < r ∧ l+r=2*x ∧
    (s = {(x,h),(l,0),(r,0)} ∨ s = {(x,0),(l,h),(r,h)})

private def Upright (n h : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  ∃ x y : ℕ, x < n ∧ y < n ∧ x ≠ y ∧ Even h ∧ s = {(x,h/2),(y,0),(y,h)}

private noncomputable def patterns (n h : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((Grid n (h+1)).powersetCard 3).filter fun s => Flat n h s ∨ Upright n h s

private theorem absolute_gap {u v : ℤ} (lt : |u| < |v|) : |v| ≤ v^2-u^2 := by
  have e : |u|+1 ≤ |v| := by omega
  have product := mul_nonneg (sub_nonneg.mpr e) (add_nonneg (abs_nonneg v) (abs_nonneg u))
  calc
    |v| ≤ |v|^2-|u|^2 := by nlinarith only [product, abs_nonneg u]
    _ = v^2-u^2 := by rw [sq_abs, sq_abs]

private theorem square_gap {u v B : ℤ} (ne : u^2 ≠ v^2) (uv : u^2-v^2 ≤ B)
    (vu : v^2-u^2 ≤ B) : |u| ≤ B ∧ |v| ≤ B := by
  have no : |u| ≠ |v| := fun e => ne ((sq_eq_sq_iff_abs_eq_abs u v).mpr e)
  rcases lt_or_gt_of_ne no with lt | gt
  · have le := (absolute_gap lt).trans vu
    exact ⟨lt.le.trans le,le⟩
  · have le := (absolute_gap gt).trans uv
    exact ⟨le,gt.le.trans le⟩

private theorem horizontal_bound {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ((a : ℤ)-b)^2 ≤ (n : ℤ)^2 := by
  have l : -(n : ℤ) ≤ (a : ℤ)-b := by omega
  have u : (a : ℤ)-b ≤ (n : ℤ) := by omega
  nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]

private theorem vertical_balance {n h xa xb xc ya yb yc : ℕ} (large : 2*n^2 < h)
    (ax : xa < n) (bx : xb < n) (cx : xc < n)
    (bottom : ya = 0 ∨ yb = 0 ∨ yc = 0) (top : ya = h ∨ yb = h ∨ yc = h)
    (legs : ((xb : ℤ)-xa)^2 + ((yb : ℤ)-ya)^2 =
      ((xc : ℤ)-xa)^2 + ((yc : ℤ)-ya)^2) :
    ((yb : ℤ)-ya)^2 = ((yc : ℤ)-ya)^2 := by
  by_contra diff
  have ub := horizontal_bound bx ax
  have uc := horizontal_bound cx ax
  have before : ((yb : ℤ)-ya)^2-((yc : ℤ)-ya)^2 ≤ (n : ℤ)^2 := by
    nlinarith only [legs,uc,sq_nonneg ((xb : ℤ)-xa)]
  have after : ((yc : ℤ)-ya)^2-((yb : ℤ)-ya)^2 ≤ (n : ℤ)^2 := by
    nlinarith only [legs,ub,sq_nonneg ((xc : ℤ)-xa)]
  obtain ⟨hb,hc⟩ := square_gap diff before after
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have wide : (2 : ℤ)*(n : ℤ)^2 < (h : ℤ) := by exact_mod_cast large
  rcases bottom with lo | lo | lo <;> rcases top with hi | hi | hi <;> omega

private theorem three_set {s : Finset (ℕ × ℕ)} {a b c : ℕ × ℕ}
    (size : s.card = 3) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : s = {a,b,c} := by
  have sub : ({a,b,c} : Finset (ℕ × ℕ)) ⊆ s := by simp [Finset.insert_subset,ha,hb,hc]
  have len : ({a,b,c} : Finset (ℕ × ℕ)).card = 3 := by simp [ab,ac,bc]
  exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm

private theorem flat_from_equal_rows {n h xa xb xc ya yb yc : ℕ} (pos : 0 < h)
    (ax : xa < n) (bx : xb < n) (cx : xc < n)
    (bottom : ya = 0 ∨ yb = 0 ∨ yc = 0) (top : ya = h ∨ yb = h ∨ yc = h)
    (row : yb = yc) (ne : (xb,yb) ≠ (xc,yc))
    (length : ((xb : ℤ)-xa)^2 = ((xc : ℤ)-xa)^2) :
    Flat n h ({(xa,ya),(xb,yb),(xc,yc)} : Finset (ℕ × ℕ)) := by
  have different : xb ≠ xc := fun e => ne (Prod.ext e row)
  have anti : (xb : ℤ)-xa = -((xc : ℤ)-xa) := by
    rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp length with same | opposite
    · omega
    · exact opposite
  have mid : xb+xc=2*xa := by omega
  have ends : (ya = h ∧ yb = 0) ∨ (ya = 0 ∧ yb = h) := by
    rcases bottom with lo | lo | lo <;> rcases top with hi | hi | hi <;> omega
  rcases lt_or_gt_of_ne different with order | order
  · refine ⟨xa,xb,xc,ax,bx,cx,order,mid,?_⟩
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl (by simp [a,b,← row])
    · exact Or.inr (by simp [a,b,← row])
  · refine ⟨xa,xc,xb,ax,cx,bx,order,by omega,?_⟩
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl (by
      ext p
      simp only [a,← row,b,Finset.mem_insert,Finset.mem_singleton]
      tauto)
    · exact Or.inr (by
      ext p
      simp only [a,← row,b,Finset.mem_insert,Finset.mem_singleton]
      tauto)

private theorem upright_from_opposite_rows {n h xa xb xc ya yb yc : ℕ} (pos : 0 < h)
    (ax : xa < n) (bx : xb < n) (byh : yb ≤ h) (cyh : yc ≤ h)
    (bottom : ya = 0 ∨ yb = 0 ∨ yc = 0) (top : ya = h ∨ yb = h ∨ yc = h)
    (row : (yb : ℤ)-ya = -((yc : ℤ)-ya))
    (length : ((xb : ℤ)-xa)^2 = ((xc : ℤ)-xa)^2)
    (area : cross (xa,ya) (xb,yb) (xc,yc) ≠ 0) :
    Upright n h ({(xa,ya),(xb,yb),(xc,yc)} : Finset (ℕ × ℕ)) := by
  have samex : (xb : ℤ)-xa = (xc : ℤ)-xa := by
    rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp length with same | opposite
    · exact same
    · have zero : cross (xa,ya) (xb,yb) (xc,yc) = 0 := by
        change ((xb : ℤ)-xa)*((yc : ℤ)-ya)-((yb : ℤ)-ya)*((xc : ℤ)-xa)=0
        rw [opposite,row]
        ring
      exact (area zero).elim
  have xeq : xb = xc := by omega
  have xpos : xa ≠ xb := by
    intro e
    apply area
    simp [cross,e,← xeq]
  have endpoints : (yb=0 ∧ yc=h) ∨ (yc=0 ∧ yb=h) := by
    rcases bottom with lo | lo | lo <;> rcases top with hi | hi | hi <;> omega
  have doubled : h=ya+ya := by rcases endpoints with ⟨lo,hi⟩ | ⟨lo,hi⟩ <;> omega
  have ymid : ya=h/2 := by omega
  refine ⟨xa,xb,ax,bx,xpos,⟨ya,doubled⟩,?_⟩
  rcases endpoints with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · simp [ymid,lo,hi,← xeq]
  · ext p
    simp only [ymid,lo,hi,← xeq,Finset.mem_insert,Finset.mem_singleton]
    tauto

/-- Any sufficiently tall spanning triangle has one of the two horizontal patterns. -/
theorem long_span_classified {n h : ℕ} (tall : 2*n^2 < h) {s : Finset (ℕ × ℕ)}
    (mem : s ∈ spans n h) : s ∈ patterns n h := by
  classical
  obtain ⟨grid,iso,low,high⟩ := Finset.mem_filter.mp mem
  obtain ⟨contents, size⟩ := Finset.mem_powersetCard.mp grid
  obtain ⟨⟨xa,ya⟩,ha,⟨xb,yb⟩,hb,⟨xc,yc⟩,hc,ab,ac,bc,eq,area⟩ := iso
  have hs := three_set size ha hb hc ab ac bc
  have bxBound (p : ℕ × ℕ) (hp : p ∈ s) : p.1 < n :=
    Finset.mem_range.mp (Finset.mem_product.mp (contents hp)).1
  have yyBound (p : ℕ × ℕ) (hp : p ∈ s) : p.2 ≤ h :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (contents hp)).2)
  have ax := bxBound _ ha
  have bx := bxBound _ hb
  have cx := bxBound _ hc
  have ends (v : ℕ) (hyp : ∃ p ∈ s, (p : ℕ × ℕ).2 = v) :
      ya=v ∨ yb=v ∨ yc=v := by
    obtain ⟨p, hp, e⟩ := hyp
    rw [hs] at hp
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hp :
      p=(xa,ya) ∨ p=(xb,yb) ∨ p=(xc,yc)) with rfl | rfl | rfl
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  have legs : ((xb : ℤ)-xa)^2+((yb : ℤ)-ya)^2 =
      ((xc : ℤ)-xa)^2+((yc : ℤ)-ya)^2 := by
    unfold dist2 at eq
    nlinarith only [eq]
  have balanced := vertical_balance tall ax bx cx (ends 0 low) (ends h high) legs
  have length : ((xb : ℤ)-xa)^2 = ((xc : ℤ)-xa)^2 := by linarith only [legs,balanced]
  rw [patterns, Finset.mem_filter]
  refine ⟨grid,?_⟩
  rw [hs]
  rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp balanced with eqRows | opp
  · exact Or.inl (flat_from_equal_rows (by omega) ax bx cx (ends 0 low) (ends h high) (by omega) bc length)
  · exact Or.inr (upright_from_opposite_rows (by omega) ax bx (yyBound _ hb) (yyBound _ hc) (ends 0 low) (ends h high) opp length area)


private noncomputable def triangles (n k : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((Grid n k).powersetCard 3).filter IsIsosceles

private theorem tri_card (n k : ℕ) : (triangles n k).card = T n k := by
  classical
  unfold T
  apply congrArg Finset.card
  ext s
  simp [triangles,Grid]

private theorem tri_mem {n k : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ triangles n k ↔ s.card=3 ∧ (∀ p ∈ s, p.1<n ∧ p.2<k) ∧ IsIsosceles s := by
  classical
  simp only [triangles, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    Grid, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨⟨bounds,size⟩,iso⟩ => ⟨size,bounds,iso⟩,
    fun ⟨size,bounds,iso⟩ => ⟨⟨bounds,size⟩,iso⟩⟩

private theorem span_mem {n h : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ spans n h ↔ s ∈ triangles n (h+1) ∧
      (∃ p ∈ s, (p : ℕ × ℕ).2=0) ∧ (∃ p ∈ s, (p : ℕ × ℕ).2=h) := by
  classical
  simp [spans,triangles,and_assoc]

private def rise : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (p.1,p.2+1)
  inj' := by
    intro p q eq
    have e := Prod.mk.inj eq
    exact Prod.ext e.1 (by omega)

private theorem shifted_dist (a b : ℕ × ℕ) : dist2 (rise a) (rise b) = dist2 a b := by
  change dist2 (a.1,a.2+1) (b.1,b.2+1) = dist2 a b
  simp [dist2,Int.natCast_add]

private theorem shifted_cross (a b c : ℕ × ℕ) : cross (rise a) (rise b) (rise c) = cross a b c := by
  change cross (a.1,a.2+1) (b.1,b.2+1) (c.1,c.2+1) = cross a b c
  simp [cross,Int.natCast_add]

private theorem shift_iso (s : Finset (ℕ × ℕ)) : IsIsosceles (s.map rise) ↔ IsIsosceles s := by
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc,dist,area⟩
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c',hc',rfl⟩ := Finset.mem_map.mp hc
    rw [shifted_dist,shifted_dist] at dist
    rw [shifted_cross] at area
    exact ⟨a',ha',b',hb',c',hc',ne_of_apply_ne rise ab,ne_of_apply_ne rise ac,
      ne_of_apply_ne rise bc,dist,area⟩
  · rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc,dist,area⟩
    refine ⟨rise a, Finset.mem_map.mpr ⟨a,ha,rfl⟩, rise b, Finset.mem_map.mpr ⟨b,hb,rfl⟩,
      rise c, Finset.mem_map.mpr ⟨c,hc,rfl⟩, fun e => ab (rise.injective e),
      fun e => ac (rise.injective e),fun e => bc (rise.injective e),?_,?_⟩
    · rwa [shifted_dist,shifted_dist]
    · rwa [shifted_cross]

private def shiftTriangle : Finset (ℕ × ℕ) ↪ Finset (ℕ × ℕ) :=
  ⟨fun s => s.map rise, Finset.map_injective rise⟩

private theorem shifted_mem {n k : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ (triangles n k).map shiftTriangle ↔
      s.card = 3 ∧ (∀ p ∈ s, p.1<n ∧ 0<p.2 ∧ p.2<k+1) ∧ IsIsosceles s := by
  constructor
  · intro hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨size,bounds,iso⟩ := tri_mem.mp ht
    refine ⟨by simpa [shiftTriangle] using size, ?_, (shift_iso t).mpr iso⟩
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨x,y⟩ := bounds q hq
    exact ⟨x,by change 0<q.2+1; omega,by change q.2+1<k+1; omega⟩
  · rintro ⟨size,bounds,iso⟩
    let drop (p : ℕ × ℕ) : ℕ × ℕ := (p.1,p.2-1)
    let t := s.image drop
    have inv (p : ℕ × ℕ) (hp : p ∈ s) : rise (drop p) = p := by
      have py := (bounds p hp).2.1
      apply Prod.ext
      · rfl
      · change p.2-1+1=p.2
        omega
    have eq : t.map rise = s := by
      ext p
      constructor
      · intro hh
        obtain ⟨q,hq,qp⟩ := Finset.mem_map.mp hh
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
        rw [inv w hw] at qp
        exact qp ▸ hw
      · intro hp
        exact Finset.mem_map.mpr ⟨drop p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,inv p hp⟩
    refine Finset.mem_map.mpr ⟨t,tri_mem.mpr ⟨?_,?_,?_⟩,eq⟩
    · rwa [← Finset.card_map rise, eq]
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨qx,qpos,qy⟩ := bounds q hq
      exact ⟨qx,by change q.2-1<k; omega⟩
    · apply (shift_iso t).mp
      rwa [eq]

private theorem span_sdiff (n h : ℕ) :
    spans n h = triangles n (h+1) \ (triangles n h ∪ (triangles n h).map shiftTriangle) := by
  classical
  ext s
  rw [span_mem, Finset.mem_sdiff, Finset.mem_union, tri_mem, shifted_mem, tri_mem]
  constructor
  · rintro ⟨⟨size,bounds,iso⟩,⟨b,hb,by0⟩,⟨t,ht,tyh⟩⟩
    refine ⟨⟨size,bounds,iso⟩,?_⟩
    rintro (⟨_, old, _⟩ | ⟨_, old, _⟩)
    · have dy := (old t ht).2
      omega
    · have dy := (old b hb).2.1
      omega
  · rintro ⟨⟨size,bounds,iso⟩,no⟩
    refine ⟨⟨size,bounds,iso⟩,?_,?_⟩
    · by_contra! missing
      apply no
      right
      refine ⟨size,?_,iso⟩
      intro p hp
      obtain ⟨x,y⟩ := bounds p hp
      exact ⟨x,by have := missing p hp; omega,y⟩
    · by_contra! missing
      apply no
      left
      refine ⟨size,?_,iso⟩
      intro p hp
      obtain ⟨x,y⟩ := bounds p hp
      exact ⟨x,by have := missing p hp; omega⟩

/-- The second difference is the number of triangles that meet both boundaries. -/
theorem second_difference (n h : ℕ) (hpos : 1 ≤ h) :
    (T n (h+1) : ℤ) - 2*(T n h : ℤ) + (T n (h-1) : ℤ) = (spans n h).card := by
  classical
  let A := triangles n h
  let B := A.map shiftTriangle
  let C := triangles n (h+1)
  have ab : A ∪ B ⊆ C := by
    intro s hs
    rw [Finset.mem_union] at hs
    apply tri_mem.mpr
    rcases hs with ha | hb
    · obtain ⟨size,bounds,iso⟩ := tri_mem.mp ha
      exact ⟨size,fun p hp => ⟨(bounds p hp).1,by have := (bounds p hp).2; omega⟩,iso⟩
    · obtain ⟨size,bounds,iso⟩ := shifted_mem.mp hb
      exact ⟨size,fun p hp => ⟨(bounds p hp).1,(bounds p hp).2.2⟩,iso⟩
  have intersect : A ∩ B = (triangles n (h-1)).map shiftTriangle := by
    ext s
    rw [Finset.mem_inter, tri_mem, shifted_mem, shifted_mem, Nat.sub_add_cancel hpos]
    constructor
    · rintro ⟨⟨size,bda,iso⟩,⟨_,bdb,_⟩⟩
      exact ⟨size,fun p hp => ⟨(bda p hp).1,(bdb p hp).2.1,(bda p hp).2⟩,iso⟩
    · rintro ⟨size,bds,iso⟩
      exact ⟨⟨size,fun p hp => ⟨(bds p hp).1,(bds p hp).2.2⟩,iso⟩,
        ⟨size,fun p hp => ⟨(bds p hp).1,(bds p hp).2.1,by have := (bds p hp).2.2; omega⟩,iso⟩⟩
  have e1 := Finset.card_sdiff_add_card_eq_card ab
  have e2 := Finset.card_union_add_card_inter A B
  have e3 : (spans n h).card = (C \ (A ∪ B)).card := by rw [span_sdiff]
  rw [← e3] at e1
  rw [intersect, Finset.card_map] at e2
  have ca : A.card = T n h := tri_card _ _
  have cb : B.card = T n h := by dsimp [B]; rw [Finset.card_map,ca]
  have cc : C.card = T n (h+1) := tri_card _ _
  rw [ca,cb,tri_card] at e2
  rw [cc] at e1
  omega


private theorem grid_point {n h x y : ℕ} (hx : x < n) (hy : y ≤ h) : (x,y) ∈ Grid n (h+1) :=
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx,Finset.mem_range.mpr (by omega)⟩

private theorem grid_triple {n h : ℕ} {a b c : ℕ × ℕ}
    (ag : a ∈ Grid n (h+1)) (bg : b ∈ Grid n (h+1)) (cg : c ∈ Grid n (h+1))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({a,b,c} : Finset (ℕ × ℕ)) ∈ (Grid n (h+1)).powersetCard 3 := by
  refine Finset.mem_powersetCard.mpr ⟨?_,by simp [ab,ac,bc]⟩
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ag
  · exact bg
  · exact cg

private theorem flat_grid {n h x l r u v : ℕ} (xn : x<n) (ln : l<n) (rn : r<n)
    (uy : u≤h) (vy : v≤h) (uv : u≠v) (lr : l<r) :
    ({(x,u),(l,v),(r,v)} : Finset (ℕ × ℕ)) ∈ (Grid n (h+1)).powersetCard 3 := by
  exact grid_triple (grid_point xn uy) (grid_point ln vy) (grid_point rn vy)
    (fun h => uv (congrArg Prod.snd h)) (fun h => uv (congrArg Prod.snd h))
    (fun h => lr.ne (congrArg Prod.fst h))

private theorem upright_grid {n h x y : ℕ} (xn : x<n) (yn : y<n) (xy : x≠y) (pos : 0<h) :
    ({(x,h/2),(y,0),(y,h)} : Finset (ℕ × ℕ)) ∈ (Grid n (h+1)).powersetCard 3 := by
  exact grid_triple (grid_point xn (by omega)) (grid_point yn (by omega)) (grid_point yn le_rfl)
    (fun h => xy (congrArg Prod.fst h)) (fun h => xy (congrArg Prod.fst h))
    (fun h => pos.ne' (congrArg Prod.snd h).symm)

private theorem pattern_mem {n h : ℕ} (pos : 0 < h) {s : Finset (ℕ × ℕ)} :
    s ∈ patterns n h ↔ Flat n h s ∨ Upright n h s := by
  classical
  rw [patterns,Finset.mem_filter]
  constructor
  · exact And.right
  · intro shape
    refine ⟨?_,shape⟩
    rcases shape with ⟨x,l,r,xn,ln,rn,lr,_,e | e⟩ | ⟨x,y,xn,yn,xy,_,e⟩
    · rw [e]
      exact flat_grid xn ln rn le_rfl (Nat.zero_le _) pos.ne' lr
    · rw [e]
      exact flat_grid xn ln rn (Nat.zero_le _) le_rfl pos.ne lr
    · rw [e]
      exact upright_grid xn yn xy pos

private theorem iso_of_triple {a b c : ℕ × ℕ} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (dim : dist2 a b = dist2 a c) (area : cross a b c ≠ 0) :
    IsIsosceles ({a,b,c} : Finset (ℕ × ℕ)) :=
  ⟨a,by simp,b,by simp,c,by simp,ab,ac,bc,dim,area⟩

private theorem flat_iso {x l r u v : ℕ} (uv : u≠v) (lr : l<r) (middle : l+r=2*x) :
    IsIsosceles ({(x,u),(l,v),(r,v)} : Finset (ℕ × ℕ)) := by
  refine iso_of_triple (fun h => uv (congrArg Prod.snd h)) (fun h => uv (congrArg Prod.snd h))
    (fun h => lr.ne (congrArg Prod.fst h)) ?_ ?_
  · have opposite : ((x : ℤ)-l) = -((x : ℤ)-r) := by omega
    change ((x : ℤ)-l)^2+((u : ℤ)-v)^2 = ((x : ℤ)-r)^2+((u : ℤ)-v)^2
    rw [opposite,neg_sq]
  · have ar : cross (x,u) (l,v) (r,v) = ((l : ℤ)-r)*((v : ℤ)-u) := by
      unfold cross
      ring
    rw [ar]
    exact mul_ne_zero (by omega) (by omega)

private theorem upright_iso {h x y : ℕ} (xy : x≠y) (pos : 0<h) (even : Even h) :
    IsIsosceles ({(x,h/2),(y,0),(y,h)} : Finset (ℕ × ℕ)) := by
  refine iso_of_triple (fun h => xy (congrArg Prod.fst h)) (fun h => xy (congrArg Prod.fst h))
    (fun e => pos.ne' (congrArg Prod.snd e).symm) ?_ ?_
  · obtain ⟨k,hk⟩ := even
    have mid : ((h/2 : ℕ) : ℤ)-0 = -(((h/2 : ℕ) : ℤ)-h) := by omega
    change ((x : ℤ)-y)^2+(((h/2 : ℕ) : ℤ)-0)^2 =
      ((x : ℤ)-y)^2+(((h/2 : ℕ) : ℤ)-h)^2
    rw [mid,neg_sq]
  · have ar : cross (x,h/2) (y,0) (y,h) = ((y : ℤ)-x)*(h : ℤ) := by
      unfold cross
      ring
    rw [ar]
    exact mul_ne_zero (by omega) (by omega)

private theorem patterns_span {n h : ℕ} (pos : 0<h) : patterns n h ⊆ spans n h := by
  classical
  intro s mem
  obtain ⟨grid,shape⟩ := Finset.mem_filter.mp mem
  rw [spans, Finset.mem_filter]
  refine ⟨grid,?_⟩
  rcases shape with ⟨x,l,r,_,_,_,lr,mid,e | e⟩ | ⟨x,y,_,_,xy,even,e⟩
  · subst s
    exact ⟨flat_iso pos.ne' lr mid,⟨(l,0),by simp,rfl⟩,⟨(x,h),by simp,rfl⟩⟩
  · subst s
    exact ⟨flat_iso pos.ne lr mid,⟨(x,0),by simp,rfl⟩,⟨(l,h),by simp,rfl⟩⟩
  · subst s
    exact ⟨upright_iso xy pos even,⟨(y,0),by simp,rfl⟩,⟨(y,h),by simp,rfl⟩⟩

private theorem spans_eq_patterns {n h : ℕ} (big : 2*n^2 < h) :
    spans n h = patterns n h :=
  Finset.Subset.antisymm (fun _ hs => long_span_classified big hs) (patterns_span (by omega))

private def heightCongr (e : ℕ ≃ ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ((Equiv.refl ℕ).prodCongr e).toEmbedding

private def setCongr (e : ℕ ≃ ℕ) : Finset (ℕ × ℕ) ↪ Finset (ℕ × ℕ) :=
  ⟨fun s => s.map (heightCongr e),Finset.map_injective (heightCongr e)⟩

private theorem mapped_pattern {n h k : ℕ} {s : Finset (ℕ × ℕ)} (e : ℕ ≃ ℕ)
    (zero : e 0=0) (top : e h=k) (mid : e (h/2)=k/2) (parity : Even h → Even k)
    (hs : Flat n h s ∨ Upright n h s) :
    Flat n k (setCongr e s) ∨ Upright n k (setCongr e s) := by
  rcases hs with ⟨x,l,r,xn,ln,rn,lr,doubled,shape | shape⟩ | ⟨x,y,xn,yn,xy,odd,shape⟩
  · exact Or.inl ⟨x,l,r,xn,ln,rn,lr,doubled,Or.inl (by simp [shape,setCongr,heightCongr,top,zero])⟩
  · exact Or.inl ⟨x,l,r,xn,ln,rn,lr,doubled,Or.inr (by simp [shape,setCongr,heightCongr,top,zero])⟩
  · exact Or.inr ⟨x,y,xn,yn,xy,parity odd,by simp [shape,setCongr,heightCongr,top,zero,mid]⟩

private theorem maps_cancel (e : ℕ ≃ ℕ) (s : Finset (ℕ × ℕ)) :
    setCongr e (setCongr e.symm s) = s := by
  have inv (p : ℕ × ℕ) : heightCongr e (heightCongr e.symm p) = p := by
    ext <;> simp [heightCongr]
  ext p
  change p ∈ (s.map (heightCongr e.symm)).map (heightCongr e) ↔ p ∈ s
  constructor
  · intro hp
    obtain ⟨q,hq,eq⟩ := Finset.mem_map.mp hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hq
    rw [inv] at eq
    exact eq ▸ hx
  · intro hp
    exact Finset.mem_map.mpr ⟨heightCongr e.symm p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,inv p⟩

private def levelSwap (h : ℕ) : ℕ ≃ ℕ :=
  (Equiv.swap (h/2) ((h+2)/2)).trans (Equiv.swap h (h+2))

private theorem swap_levels (h : ℕ) (big : 4 ≤ h) :
    levelSwap h 0=0 ∧ levelSwap h h=h+2 ∧ levelSwap h (h/2)=(h+2)/2 := by
  have z1 : 0 ≠ h/2 := by omega
  have z2 : 0 ≠ (h+2)/2 := by omega
  have z3 : 0 ≠ h := by omega
  have z4 : 0 ≠ h+2 := by omega
  have h1 : h ≠ h/2 := by omega
  have h2 : h ≠ (h+2)/2 := by omega
  have m2 : (h+2)/2 ≠ h+2 := by omega
  unfold levelSwap
  simp only [Equiv.trans_apply]
  refine ⟨?_,?_,?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne z1 z2,Equiv.swap_apply_of_ne_of_ne z3 z4]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h2.symm m2]

private theorem pattern_period (n h : ℕ) (big : 4 ≤ h) :
    (patterns n (h+2)).card = (patterns n h).card := by
  classical
  let e := levelSwap h
  obtain ⟨z,t,m⟩ := swap_levels h big
  have ep : Even h ↔ Even (h+2) := by
    constructor <;> intro a <;> obtain ⟨k,kh⟩ := a
    · exact ⟨k+1,by omega⟩
    · exact ⟨k-1,by omega⟩
  have images : (patterns n h).map (setCongr e) = patterns n (h+2) := by
    ext s
    constructor
    · intro inp
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp inp
      exact (pattern_mem (by omega)).mpr (mapped_pattern e z t m ep.mp ((pattern_mem (by omega)).mp ha))
    · intro inp
      have z' : e.symm 0=0 := (congrArg e.symm z.symm).trans (e.symm_apply_apply 0)
      have t' : e.symm (h+2)=h := (congrArg e.symm t.symm).trans (e.symm_apply_apply h)
      have m' : e.symm ((h+2)/2)=h/2 := (congrArg e.symm m.symm).trans (e.symm_apply_apply (h/2))
      have src : setCongr e.symm s ∈ patterns n h := (pattern_mem (by omega)).mpr
        (mapped_pattern e.symm z' t' m' ep.mpr ((pattern_mem (by omega)).mp inp))
      exact Finset.mem_map.mpr ⟨_,src,maps_cancel e s⟩
  rw [← images,Finset.card_map]

/-! Chai Wah Wu proved this recurrence by counting triangles meeting both
horizontal boundaries. The formal proof uses a height bound sufficient for
the same two geometric forms, then maps the three relevant rows between
heights of equal parity. -/

theorem recurrence : type_of% @OMA.S_oeis_a271910.main := by
  intro n hn
  refine ⟨2*n^2+7, fun k hk => ?_⟩
  let h := k-3
  have lt : 2*n^2 < h := by dsimp [h]; omega
  have hfour : 4 ≤ h := by dsimp [h]; omega
  have eqspan : (spans n (h+2)).card = (spans n h).card := by
    rw [spans_eq_patterns (by omega : 2*n^2 < h+2),spans_eq_patterns lt,pattern_period n h hfour]
  have a := second_difference n (h+2) (by omega)
  have b := second_difference n h (by omega)
  rw [eqspan] at a
  have e0 : h+2+1=k := by dsimp [h]; omega
  have e1 : h+2=k-1 := by dsimp [h]; omega
  have e2 : h+2-1=k-2 := by dsimp [h]; omega
  have e3 : h+1=k-2 := by dsimp [h]; omega
  have e4 : h-1=k-4 := by dsimp [h]; omega
  rw [e0,e2,e1] at a
  rw [e3,e4] at b
  change (T n (k-2) : ℤ)-2*(T n (k-3) : ℤ)+(T n (k-4) : ℤ) = _ at b
  linarith only [a,b]

end OMA.R_oeis_a271910_R1

theorem OMA.solution : type_of% @OMA.S_oeis_a271910.main := OMA.R_oeis_a271910_R1.recurrence
