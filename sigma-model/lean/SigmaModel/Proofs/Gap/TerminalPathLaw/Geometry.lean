module

public import SigmaModel.Defs.Gap.Last
public import SigmaModel.Statements.Prob.Path

/-!
# The rectangle of the four faces at a vertex, for `GapTerminalPathLaw` (P2:L6187, L6209)

The union of the four faces at a vertex is the image of a finite rectangle with sides between
`K` and `4K`. Its perimeter lies outside the interior, and bonds between two of its sites are
rectangle edges.
-/

public section

namespace SigmaModel.GapTerminalPathLaw

/-- The sites of the rectangle with origin `o`. -/
@[expose] def emb {R a b : ℕ} (o : Site R R) (p : ProbRect a b) : Site R R :=
  o + ((p.1.val : ZMod R), (p.2.val : ZMod R))

/-- The range of `emb`. -/
@[expose] def box {R : ℕ} (o : Site R R) (a b : ℕ) : Finset (Site R R) :=
  Finset.univ.image (emb (a := a) (b := b) o)

private theorem cast_inj {R m k : ℕ} (hm : m < R) (hk : k < R)
    (h : (m : ZMod R) = (k : ZMod R)) : m = k := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hk] at this

theorem emb_injective {R a b : ℕ} (o : Site R R) (ha : a + 2 ≤ R) (hb : b + 2 ≤ R) :
    Function.Injective (emb (a := a) (b := b) o) := by
  intro p p' h
  have h' := add_left_cancel h
  have h1 := cast_inj (by omega) (by omega) (Prod.mk.inj h').1
  have h2 := cast_inj (by omega) (by omega) (Prod.mk.inj h').2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem mem_box {R a b : ℕ} {o x : Site R R} : x ∈ box o a b ↔ ∃ p : ProbRect a b, emb o p = x := by
  simp [box]

/-- A bond between two sites of the rectangle is an edge of the rectangle. -/
theorem edge_of_step {R a b : ℕ} (o : Site R R) (ha : a + 2 ≤ R) (hb : b + 2 ≤ R)
    {p p' : ProbRect a b} (μ : Fin 2) (h : emb o p + step R R μ = emb o p') :
    probRectEdge p p' := by
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hp1' := p'.1.isLt
  have hp2' := p'.2.isLt
  unfold emb at h
  rw [add_assoc] at h
  have h' := add_left_cancel h
  fin_cases μ
  · have h1 : ((p.1.val + 1 : ℕ) : ZMod R) = (p'.1.val : ZMod R) := by
      have := (Prod.mk.inj h').1
      simpa [step] using this
    have h2 : ((p.2.val : ℕ) : ZMod R) = (p'.2.val : ZMod R) := by
      have := (Prod.mk.inj h').2
      simpa [step] using this
    exact Or.inl ⟨cast_inj (by omega) (by omega) h1,
      Fin.ext (cast_inj (by omega) (by omega) h2)⟩
  · have h1 : ((p.1.val : ℕ) : ZMod R) = (p'.1.val : ZMod R) := by
      have := (Prod.mk.inj h').1
      simpa [step] using this
    have h2 : ((p.2.val + 1 : ℕ) : ZMod R) = (p'.2.val : ZMod R) := by
      have := (Prod.mk.inj h').2
      simpa [step] using this
    exact Or.inr ⟨cast_inj (by omega) (by omega) h2,
      Fin.ext (cast_inj (by omega) (by omega) h1)⟩

private theorem natAbs_one {R : ℕ} (hR : 3 ≤ R) :
    (1 : ZMod R).valMinAbs.natAbs = 1 ∧ (-1 : ZMod R).valMinAbs.natAbs = 1 := by
  have : NeZero R := ⟨by omega⟩
  have h1 : (1 : ZMod R).valMinAbs = 1 :=
    (ZMod.valMinAbs_spec _ _).2 ⟨by simp, by constructor <;> omega⟩
  have h2 : (-1 : ZMod R).valMinAbs = -1 :=
    (ZMod.valMinAbs_spec _ _).2 ⟨by simp, by constructor <;> omega⟩
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

private theorem eq_of_natAbs {R : ℕ} (d : ZMod R) (k : ℕ) (h : d.valMinAbs.natAbs = k) :
    d = (k : ZMod R) ∨ d = -(k : ZMod R) := by
  have hd := ZMod.coe_valMinAbs d
  rcases Int.natAbs_eq d.valMinAbs with e | e
  · left
    rw [← hd, e, h, Int.cast_natCast]
  · right
    rw [← hd, e, h, Int.cast_neg, Int.cast_natCast]

/-- The neighbours of a site at graph distance one. -/
private theorem of_siteDist_one {R : ℕ} {x y : Site R R} (h : siteDist x y = 1) :
    y = x + (1, 0) ∨ y = x + (-1, 0) ∨ y = x + (0, 1) ∨ y = x + (0, -1) := by
  unfold siteDist at h
  have key : ((x.1 - y.1).valMinAbs.natAbs = 1 ∧ (x.2 - y.2).valMinAbs.natAbs = 0) ∨
      ((x.1 - y.1).valMinAbs.natAbs = 0 ∧ (x.2 - y.2).valMinAbs.natAbs = 1) := by omega
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e2 : y.2 = x.2 := by
      have := eq_of_natAbs _ _ h2
      simp only [Nat.cast_zero, neg_zero, or_self, sub_eq_zero] at this
      exact this.symm
    rcases eq_of_natAbs _ _ h1 with e | e
    · refine Or.inr (Or.inl (Prod.ext ?_ (by simpa using e2)))
      rw [Nat.cast_one] at e
      change y.1 = x.1 + -1
      linear_combination -e
    · refine Or.inl (Prod.ext ?_ (by simpa using e2))
      rw [Nat.cast_one] at e
      change y.1 = x.1 + 1
      linear_combination -e
  · have e1 : y.1 = x.1 := by
      have := eq_of_natAbs _ _ h1
      simp only [Nat.cast_zero, neg_zero, or_self, sub_eq_zero] at this
      exact this.symm
    rcases eq_of_natAbs _ _ h2 with e | e
    · refine Or.inr (Or.inr (Or.inr (Prod.ext (by simpa using e1) ?_)))
      rw [Nat.cast_one] at e
      change y.2 = x.2 + -1
      linear_combination -e
    · refine Or.inr (Or.inr (Or.inl (Prod.ext (by simpa using e1) ?_)))
      rw [Nat.cast_one] at e
      change y.2 = x.2 + 1
      linear_combination -e

/-- An interior point of the rectangle has all its neighbours in the rectangle. -/
theorem neighbour_mem {R a b : ℕ} (o : Site R R) {p : ProbRect a b} (hp : ¬probRectBoundary p)
    {y : Site R R}
    (h : y = emb o p + (1, 0) ∨ y = emb o p + (-1, 0) ∨ y = emb o p + (0, 1) ∨
      y = emb o p + (0, -1)) : y ∈ box o a b := by
  unfold probRectBoundary at hp
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  rw [mem_box]
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨(⟨p.1.val + 1, by omega⟩, p.2), ?_⟩
    unfold emb
    rw [add_assoc]
    congr 1
    exact Prod.ext (by simp) (by simp)
  · refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), ?_⟩
    unfold emb
    rw [add_assoc]
    congr 1
    refine Prod.ext ?_ (by simp)
    change ((p.1.val - 1 : ℕ) : ZMod R) = (p.1.val : ZMod R) + -1
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_add_neg]
  · refine ⟨(p.1, ⟨p.2.val + 1, by omega⟩), ?_⟩
    unfold emb
    rw [add_assoc]
    congr 1
    exact Prod.ext (by simp) (by simp)
  · refine ⟨(p.1, ⟨p.2.val - 1, by omega⟩), ?_⟩
    unfold emb
    rw [add_assoc]
    congr 1
    refine Prod.ext (by simp) ?_
    change ((p.2.val - 1 : ℕ) : ZMod R) = (p.2.val : ZMod R) + -1
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_add_neg]

/-- A bond with exactly one end in the rectangle ends on the perimeter. -/
theorem perimeter_of_bond {R a b : ℕ} (o : Site R R) {p : ProbRect a b} {y : Site R R}
    (hy : y ∉ box o a b) (μ : Fin 2)
    (h : y = emb o p + step R R μ ∨ y + step R R μ = emb o p) : probRectBoundary p := by
  by_contra hp
  refine hy (neighbour_mem o hp ?_)
  rcases h with h | h
  · fin_cases μ
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · have h' : y = emb o p + -step R R μ := by rw [← h, add_neg_cancel_right]
    fin_cases μ
    · refine Or.inr (Or.inl (h'.trans (congrArg _ ?_)))
      exact Prod.ext rfl neg_zero
    · refine Or.inr (Or.inr (Or.inr (h'.trans (congrArg _ ?_))))
      exact Prod.ext neg_zero rfl

/-- The perimeter of the rectangle is not in its interior. -/
theorem perimeter_mem_boundary {R a b : ℕ} (o : Site R R) (ha : a + 2 ≤ R) (hb : b + 2 ≤ R)
    (hR : 3 ≤ R) {p : ProbRect a b} (hp : probRectBoundary p) :
    emb o p ∈ Gap.boundary (box o a b) := by
  classical
  unfold Gap.boundary
  rw [Finset.mem_filter]
  refine ⟨mem_box.2 ⟨p, rfl⟩, ?_⟩
  have h1 := (natAbs_one hR).1
  have h2 := (natAbs_one hR).2
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have dist1 (x y : Site R R) (h : (x.1 - y.1 = 1 ∨ x.1 - y.1 = -1) ∧ x.2 - y.2 = 0) :
      siteDist x y = 1 := by
    unfold siteDist
    rw [h.2, ZMod.valMinAbs_zero]
    rcases h.1 with e | e <;> rw [e] <;> simp [h1, h2]
  have dist2 (x y : Site R R) (h : x.1 - y.1 = 0 ∧ (x.2 - y.2 = 1 ∨ x.2 - y.2 = -1)) :
      siteDist x y = 1 := by
    unfold siteDist
    rw [h.1, ZMod.valMinAbs_zero]
    rcases h.2 with e | e <;> rw [e] <;> simp [h1, h2]
  have low (m c : ℕ) (hm : m ≤ c) (hc : c + 2 ≤ R) : (m : ZMod R) ≠ -1 := by
    intro h
    have h0 : ((m + 1 : ℕ) : ZMod R) = ((0 : ℕ) : ZMod R) := by
      rw [Nat.cast_add, h]; simp
    have := cast_inj (by omega) (by omega) h0
    omega
  have high (m c : ℕ) (hm : m ≤ c) (hc : c + 2 ≤ R) : (m : ZMod R) ≠ (c : ZMod R) + 1 := by
    intro h
    have h0 : (m : ZMod R) = ((c + 1 : ℕ) : ZMod R) := by
      rw [h, Nat.cast_add, Nat.cast_one]
    have := cast_inj (by omega) (by omega) h0
    omega
  rcases hp with h | h | h | h
  · refine ⟨emb o p + (-1, 0), fun hm => ?_, dist1 _ _ ⟨Or.inl (by simp), by simp⟩⟩
    obtain ⟨p', hp'⟩ := mem_box.1 hm
    unfold emb at hp'
    rw [add_assoc] at hp'
    have := (Prod.mk.inj (add_left_cancel hp')).1
    simp only [h, Nat.cast_zero, zero_add] at this
    exact low _ a (Nat.le_of_lt_succ p'.1.isLt) ha this
  · refine ⟨emb o p + (1, 0), fun hm => ?_, dist1 _ _ ⟨Or.inr (by simp), by simp⟩⟩
    obtain ⟨p', hp'⟩ := mem_box.1 hm
    unfold emb at hp'
    rw [add_assoc] at hp'
    have := (Prod.mk.inj (add_left_cancel hp')).1
    simp only [h] at this
    exact high _ a (Nat.le_of_lt_succ p'.1.isLt) ha this
  · refine ⟨emb o p + (0, -1), fun hm => ?_, dist2 _ _ ⟨by simp, Or.inl (by simp)⟩⟩
    obtain ⟨p', hp'⟩ := mem_box.1 hm
    unfold emb at hp'
    rw [add_assoc] at hp'
    have := (Prod.mk.inj (add_left_cancel hp')).2
    simp only [h, Nat.cast_zero, zero_add] at this
    exact low _ b (Nat.le_of_lt_succ p'.2.isLt) hb this
  · refine ⟨emb o p + (0, 1), fun hm => ?_, dist2 _ _ ⟨by simp, Or.inr (by simp)⟩⟩
    obtain ⟨p', hp'⟩ := mem_box.1 hm
    unfold emb at hp'
    rw [add_assoc] at hp'
    have := (Prod.mk.inj (add_left_cancel hp')).2
    simp only [h] at this
    exact high _ b (Nat.le_of_lt_succ p'.2.isLt) hb this

/-- A site of the rectangle which is not in its interior has a neighbour outside, so it is a
point of the perimeter. -/
theorem perimeter_of_boundary {R a b : ℕ} (o : Site R R) {p : ProbRect a b}
    (h : emb o p ∈ Gap.boundary (box o a b)) : probRectBoundary p := by
  classical
  unfold Gap.boundary at h
  rw [Finset.mem_filter] at h
  obtain ⟨-, y, hy, hd⟩ := h
  by_contra hp
  exact hy (neighbour_mem o hp (of_siteDist_one hd))

/-- The cyclic interval of one axis belonging to the cell `c`. -/
private def axisSet (K R : ℕ) (c : ZMod (R / K)) : Finset (ZMod R) :=
  (Finset.range (Cal.axisWidth K R c.val + 1)).image
    fun i : ℕ => (Compact.terminalStart K R c.val : ZMod R) + (i : ZMod R)

private theorem start_succ {K R : ℕ} [NeZero (R / K)] (c : ZMod (R / K)) (hw : 2 ≤ R / K) :
    ((Compact.terminalStart K R (c - 1).val : ℕ) : ZMod R) +
      (Cal.axisWidth K R (c - 1).val : ZMod R) = (Compact.terminalStart K R c.val : ZMod R) := by
  have : Fact (1 < R / K) := ⟨by omega⟩
  set d := (c - 1).val with hd
  have hdlt : d < R / K := ZMod.val_lt _
  have hc : c.val = (d + 1) % (R / K) := by
    have : c = (c - 1) + 1 := by rw [sub_add_cancel]
    conv_lhs => rw [this]
    rw [ZMod.val_add, ← hd, ZMod.val_one]
  have hsum : Compact.terminalStart K R d + Cal.axisWidth K R d = K * (d + 1) + R % K := by
    unfold Compact.terminalStart Cal.axisWidth
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [← Nat.cast_add, hsum, hc]
  rcases Nat.lt_or_ge (d + 1) (R / K) with h | h
  · rw [Nat.mod_eq_of_lt h]
    unfold Compact.terminalStart
    rw [ite_eq_right (Nat.succ_ne_zero d)]
  · have e : d + 1 = R / K := by omega
    rw [e, Nat.mod_self, Nat.div_add_mod, ZMod.natCast_self]
    simp [Compact.terminalStart]

private theorem axis_union {K R : ℕ} [NeZero (R / K)] (c : ZMod (R / K)) (hw : 2 ≤ R / K) :
    axisSet K R (c - 1) ∪ axisSet K R c =
      (Finset.range (Cal.axisWidth K R (c - 1).val + Cal.axisWidth K R c.val + 1)).image
        fun i : ℕ => (Compact.terminalStart K R (c - 1).val : ZMod R) + (i : ZMod R) := by
  have hs := start_succ c hw
  unfold axisSet
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · refine ⟨Cal.axisWidth K R (c - 1).val + i, by omega, ?_⟩
      rw [Nat.cast_add, ← add_assoc, hs]
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < Cal.axisWidth K R (c - 1).val + 1
    · exact Or.inl ⟨i, h, rfl⟩
    · refine Or.inr ⟨i - Cal.axisWidth K R (c - 1).val, by omega, ?_⟩
      rw [← hs, add_assoc, ← Nat.cast_add]
      congr 2
      omega

private theorem axis_width {K R : ℕ} (hK : 0 < K) (y : ℕ) :
    K ≤ Cal.axisWidth K R y ∧ Cal.axisWidth K R y ≤ 2 * K := by
  have := Nat.mod_lt R hK
  unfold Cal.axisWidth
  split_ifs <;> omega

private theorem faceSites_eq {K R : ℕ} (y : Site (R / K) (R / K)) :
    Cal.faceSites (R := R) (K := K) y = axisSet K R y.1 ×ˢ axisSet K R y.2 := by
  ext x
  simp only [Cal.faceSites, axisSet, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨⟨i.val, i.isLt, rfl⟩, ⟨j.val, j.isLt, rfl⟩⟩
  · rintro ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Prod.ext h1 h2⟩

/-- The four faces at a vertex form a rectangle. P2:L6187. -/
theorem incident_eq_box {K R : ℕ} [NeZero (R / K)] (hK : 2 ≤ K) (hw : 5 ≤ R / K)
    (z : Site (R / K) (R / K)) :
    ∃ (a b : ℕ) (o : Site R R), K ≤ a ∧ a ≤ 4 * K ∧ K ≤ b ∧ b ≤ 4 * K ∧ a + 2 ≤ R ∧
      b + 2 ≤ R ∧ Cal.incident (R := R) (K := K) z = box o a b := by
  have hR : 5 * K ≤ R := (Nat.le_div_iff_mul_le (by omega)).1 hw
  set a := Cal.axisWidth K R (z.1 - 1).val + Cal.axisWidth K R z.1.val with ha
  set b := Cal.axisWidth K R (z.2 - 1).val + Cal.axisWidth K R z.2.val with hb
  have h1 := axis_width (R := R) (by omega : 0 < K) (z.1 - 1).val
  have h2 := axis_width (R := R) (by omega : 0 < K) z.1.val
  have h3 := axis_width (R := R) (by omega : 0 < K) (z.2 - 1).val
  have h4 := axis_width (R := R) (by omega : 0 < K) z.2.val
  have one (c : ZMod (R / K)) :
      Cal.axisWidth K R (c - 1).val + Cal.axisWidth K R c.val + 2 ≤ R := by
    have : Fact (1 < R / K) := ⟨by omega⟩
    have h01 : (c - 1).val ≠ 0 ∨ c.val ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not, ZMod.val_eq_zero, ZMod.val_eq_zero] at h
      rw [h.2, zero_sub, neg_eq_zero] at h
      exact one_ne_zero h.1
    have := Nat.mod_lt R (by omega : 0 < K)
    unfold Cal.axisWidth
    split_ifs <;> omega
  refine ⟨a, b, ((Compact.terminalStart K R (z.1 - 1).val : ZMod R),
    (Compact.terminalStart K R (z.2 - 1).val : ZMod R)), by omega, by omega, by omega,
    by omega, one z.1, one z.2, ?_⟩
  have hu : Cal.incident (R := R) (K := K) z =
      (axisSet K R (z.1 - 1) ∪ axisSet K R z.1) ×ˢ
        (axisSet K R (z.2 - 1) ∪ axisSet K R z.2) := by
    have e0 : z - step (R / K) (R / K) 0 = (z.1 - 1, z.2) := Prod.ext rfl (sub_zero _)
    have e1 : z - step (R / K) (R / K) 1 = (z.1, z.2 - 1) := Prod.ext (sub_zero _) rfl
    have e01 : z - step (R / K) (R / K) 0 - step (R / K) (R / K) 1 = (z.1 - 1, z.2 - 1) := by
      rw [e0]
      exact Prod.ext (sub_zero _) rfl
    unfold Cal.incident
    rw [e01, e0, e1, faceSites_eq, faceSites_eq, faceSites_eq, faceSites_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_product]
    tauto
  rw [hu, axis_union z.1 (by omega), axis_union z.2 (by omega), ← ha, ← hb]
  ext x
  simp only [box, emb, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Prod.ext h1 h2⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨⟨i.val, i.isLt, rfl⟩, ⟨j.val, j.isLt, rfl⟩⟩

end SigmaModel.GapTerminalPathLaw
