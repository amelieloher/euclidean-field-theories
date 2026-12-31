module

public import SigmaModel.Statements.Obs.Density

/-!
# InitialPrefix (paper L1096–L1103)

Square-torus component weights and their bounds.
Adapted from an earlier version in this project.
-/

@[expose] public section

open MeasureTheory
open scoped Classical

namespace SigmaModel.InitialSquare

variable {n l : ℕ}

/-! ### Plane and torus -/

/-- the image of a bond of the plane -/
def tb (l : ℕ) (e : Bond 0) : Bond l := (toTorus l e.1, e.2)

theorem tb_zero (e : Bond 0) : tb 0 e = e := rfl

theorem toTorus_add (x y : Site 0 0) : toTorus l (x + y) = toTorus l x + toTorus l y := by
  have h : ∀ a b : ZMod 0, coordInt (a + b) = coordInt a + coordInt b := fun a b => rfl
  simp only [toTorus]
  exact Prod.ext (by simp [h]) (by simp [h])

theorem toTorus_step (i : Fin 2) : toTorus l (step 0 0 i) = step l l i := by
  have h0 : coordInt 0 = 0 := rfl
  have h1 : coordInt 1 = 1 := rfl
  fin_cases i <;> simp [toTorus, step, h0, h1]

theorem tb_tip (e : Bond 0) : (tb l e).tip = toTorus l e.tip := by
  simp only [Bond.tip, tb, toTorus_add, toTorus_step]

theorem toTorus_liftSite (x : Site l l) : toTorus l (liftSite x) = x := by
  have h : ∀ z : ℤ, coordInt ((z : ℤ) : ZMod 0) = z := fun z => by simp [coordInt]
  simp only [toTorus, liftSite]
  exact Prod.ext (by simp [h]) (by simp [h])

theorem unfold_diff (q : Config (Site l l) n) (f : Bond 0) : bondDiff (unfold q) f = bondDiff q (tb
  l f) := by
  simp only [bondDiff, unfold, tb_tip]; rfl

/-- the integer vector -/
def vec (l : ℕ) (a b : ℤ) : Site l l := ((a : ZMod l), (b : ZMod l))

theorem vec_zero : vec l 0 0 = 0 := by simp [vec]

theorem toTorus_vec (a b : ℤ) : toTorus l (vec 0 a b) = vec l a b := rfl

theorem step_eq (i : Fin 2) : step l l i = vec l (if i = 0 then 1 else 0) (if i = 1 then 1 else 0)
  := by
  fin_cases i <;> simp [step, vec]

theorem vec_add (a b c d : ℤ) : vec l a b + vec l c d = vec l (a + c) (b + d) := by simp [vec]

/-! ### Boxes -/

/-- the box of radius `M` -/
def box (M : ℕ) (x : Site l l) : Finset (Site l l) :=
  (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).image fun s => x + vec l s.1 s.2

theorem mem_box {M : ℕ} {x y : Site l l} :
    y ∈ box M x ↔ ∃ a b : ℤ, |a| ≤ M ∧ |b| ≤ M ∧ y = x + vec l a b := by
  simp only [box, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists, abs_le]
  constructor
  · rintro ⟨a, b, ⟨h1, h2⟩, rfl⟩; exact ⟨a, b, h1, h2, rfl⟩
  · rintro ⟨a, b, h1, h2, rfl⟩; exact ⟨a, b, ⟨h1, h2⟩, rfl⟩

theorem self_mem_box (M : ℕ) (x : Site l l) : x ∈ box M x :=
  mem_box.mpr ⟨0, 0, by simp, by simp, by simp [vec_zero]⟩

theorem box_symm {M : ℕ} {x y : Site l l} (h : y ∈ box M x) : x ∈ box M y := by
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp h
  exact mem_box.mpr ⟨-a, -b, by simpa, by simpa, by rw [add_assoc, vec_add]; simp [vec_zero]⟩

theorem box_trans {M N : ℕ} {x y z : Site l l} (h : y ∈ box M x) (h' : z ∈ box N y) : z ∈ box (M +
  N) x := by
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp h
  obtain ⟨c, d, h3, h4, rfl⟩ := mem_box.mp h'
  refine mem_box.mpr ⟨a + c, b + d, ?_, ?_, by rw [add_assoc, vec_add]⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add h1 h3)
  · push_cast; exact (abs_add_le _ _).trans (add_le_add h2 h4)

theorem box_mono {M N : ℕ} (h : M ≤ N) (x : Site l l) : box M x ⊆ box N x := by
  intro y hy
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp hy
  exact mem_box.mpr ⟨a, b, h1.trans (by exact_mod_cast h), h2.trans (by exact_mod_cast h), rfl⟩

theorem image_box (M : ℕ) (x : Site 0 0) : (box M x).image (toTorus l) = box M (toTorus l x) := by
  ext y
  simp only [Finset.mem_image, mem_box]
  constructor
  · rintro ⟨z, ⟨a, b, h1, h2, rfl⟩, rfl⟩
    exact ⟨a, b, h1, h2, by rw [toTorus_add, toTorus_vec]⟩
  · rintro ⟨a, b, h1, h2, rfl⟩
    exact ⟨_, ⟨a, b, h1, h2, rfl⟩, by rw [toTorus_add, toTorus_vec]⟩

theorem card_box_le (M : ℕ) (x : Site l l) : (box M x).card ≤ (2 * M + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc, sq]
  have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [this]

theorem tip_mem_box (e : Bond l) : e.tip ∈ box 1 e.1 := by
  refine mem_box.mpr ⟨if e.2 = 0 then 1 else 0, if e.2 = 1 then 1 else 0, ?_, ?_, ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp
  · rw [Bond.tip, step_eq]

/-- the two balls of one bond -/
def near (M : ℕ) (e : Bond l) : Finset (Site l l) := box M e.1 ∪ box M e.tip

theorem near_sub_box (M : ℕ) (e : Bond l) : near M e ⊆ box (M + 1) e.1 := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact box_mono (Nat.le_succ _) _ h
  · have := box_trans (tip_mem_box e) h
    rwa [add_comm] at this

theorem base_mem_near (M : ℕ) (e : Bond l) : e.1 ∈ near M e := Finset.mem_union_left _ (self_mem_box
  _ _)
theorem tip_mem_near (M : ℕ) (e : Bond l) : e.tip ∈ near M e := Finset.mem_union_right _
  (self_mem_box _ _)

theorem image_near (M : ℕ) (e : Bond 0) : (near M e).image (toTorus l) = near M (tb l e) := by
  rw [near, Finset.image_union, image_box, image_box, near, tb_tip]; rfl

/-- the union of the balls of the assigned bonds -/
def ballUnion (M : ℕ) (J : Finset (Bond l)) : Finset (Site l l) := J.biUnion (near M)

theorem mem_ballUnion {M : ℕ} {J : Finset (Bond l)} {x : Site l l} : x ∈ ballUnion M J ↔ ∃ e ∈ J, x
  ∈ near M e := by
  simp [ballUnion]

/-- the bonds with both ends in `P` -/
def innerBonds (P : Finset (Site l l)) : Finset (Bond l) := (P ×ˢ Finset.univ).filter fun e => e.tip
  ∈ P

theorem mem_innerBonds {P : Finset (Site l l)} {e : Bond l} : e ∈ innerBonds P ↔ e.1 ∈ P ∧ e.tip ∈ P
  := by
  simp [innerBonds]

theorem sub_innerBonds {M : ℕ} (J : Finset (Bond l)) : J ⊆ innerBonds (ballUnion M J) := fun e he =>
  mem_innerBonds.mpr ⟨mem_ballUnion.mpr ⟨e, he, base_mem_near _ _⟩, mem_ballUnion.mpr ⟨e, he,
    tip_mem_near _ _⟩⟩

/-! ### Touching bonds and connected sets of bonds -/

/-- the balls of `a` and `b` intersect, both assigned -/
def Touch (M : ℕ) (J : Finset (Bond l)) (a b : Bond l) : Prop := a ∈ J ∧ b ∈ J ∧ ¬ Disjoint (near M
  a) (near M b)

/-- connected by intersections of the balls (L1097) -/
def Linked (M : ℕ) (J : Finset (Bond l)) : Prop := ∀ e ∈ J, ∀ f ∈ J, Relation.ReflTransGen (Touch M
  J) e f

theorem Touch.symm {M : ℕ} {J : Finset (Bond l)} {a b : Bond l} (h : Touch M J a b) : Touch M J b a
  :=
  ⟨h.2.1, h.1, fun h' => h.2.2 h'.symm⟩

/-! ### The weights -/

/-- the square of `e` is switched off by a bond over `J` -/
def Off (R u : ℝ) (J : Finset (Bond l)) (q : Config (Site l l) n) (e : Bond l) : Prop :=
  ∃ f : Bond 0, tb l f ∈ J ∧ u * Real.exp (bondDist (liftSite e.1, e.2) f / R) < ‖bondDiff (unfold
    q) f‖

/-- energy removed by the bonds of `J` -/
noncomputable def removed (G : StepGeometry) (M : ℕ) (u : ℝ) (J : Finset (Bond l)) (q : Config (Site
  l l) n) : ℝ :=
  ∑ e ∈ J, (‖bondDiff q e‖ ^ 2 / 2 - G.dStar * u * ‖bondDiff q e‖) +
    ∑ e ∈ innerBonds (ballUnion M J),
      if ‖bondDiff q e‖ ≤ u ∧ Off G.rStar u J q e then (1 - G.c₀) * ‖bondDiff q e‖ ^ 2 / 2 else 0

/-- the shape of a label -/
def Shape (M : ℕ) (P : Finset (Site l l)) (J : Finset (Bond l)) : Prop :=
  J.Nonempty ∧ P = ballUnion M J ∧ Linked M J

/-- The signed weights of level zero (L1096-L1103). -/
noncomputable def weight (G : StepGeometry) (M : ℕ) (β u : ℝ) : CoverFamily n l := fun P J q =>
  if Shape M P J ∧ ∀ e ∈ J, u < ‖bondDiff q e‖ then Real.exp (-(β * removed G M u J q)) else 0

/-- The weight depends only on the chords of the bonds inside the support. -/
theorem weight_congr (G : StepGeometry) (M : ℕ) (β u : ℝ) {P : Finset (Site l l)} {J : Finset (Bond
  l)}
    {q q' : Config (Site l l) n} (h : ∀ e ∈ innerBonds P, ‖bondDiff q e‖ = ‖bondDiff q' e‖) :
    weight G M β u P J q = weight G M β u P J q' := by
  unfold weight
  by_cases hS : Shape M P J
  · have hJ : ∀ e ∈ J, ‖bondDiff q e‖ = ‖bondDiff q' e‖ := fun e he => h e (hS.2.1 ▸ sub_innerBonds
    J he)
    have h1 : (∀ e ∈ J, u < ‖bondDiff q e‖) ↔ ∀ e ∈ J, u < ‖bondDiff q' e‖ :=
      forall₂_congr fun e he => by rw [hJ e he]
    have hoff : ∀ e, Off G.rStar u J q e ↔ Off G.rStar u J q' e := fun e =>
      exists_congr fun f => and_congr_right fun hf => by rw [unfold_diff, unfold_diff, hJ _ hf]
    have h2 : removed G M u J q = removed G M u J q' := by
      unfold removed
      congr 1
      · exact Finset.sum_congr rfl fun e he => by rw [hJ e he]
      · exact Finset.sum_congr rfl fun e he => by rw [h e (hS.2.1 ▸ he), hoff]
    simp only [h1, h2]
  · rw [ite_eq_right fun h => hS h.1, ite_eq_right fun h => hS h.1]

theorem weight_local (G : StepGeometry) (M : ℕ) (β u : ℝ) (P : Finset (Site l l)) (J : Finset (Bond
  l)) :
    DependsOn (weight (n := n) G M β u P J) (P : Set (Site l l)) := fun q q' h =>
  weight_congr G M β u fun e he => by
    rw [bondDiff, bondDiff, h _ (mem_innerBonds.mp he).1, h _ (mem_innerBonds.mp he).2]

theorem weight_invariant (G : StepGeometry) (M : ℕ) (β u : ℝ) (P : Finset (Site l l)) (J : Finset
  (Bond l))
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site l l) n) :
    weight G M β u P J (rotConfig g q) = weight G M β u P J q :=
  weight_congr G M β u fun e _ => by
    have : bondDiff (rotConfig g q) e = g (bondDiff q e) := by simp [bondDiff, rotConfig, rotSpin]
    rw [this, g.norm_map]

theorem measurable_norm_diff (e : Bond l) : Measurable fun q : Config (Site l l) n => ‖bondDiff q e‖
  := by
  have := measurable_pi_apply (X := fun _ : Site l l => Sph n)
  unfold bondDiff
  exact ((measurable_subtype_coe.comp (this e.tip)).sub (measurable_subtype_coe.comp (this
    e.1))).norm

local instance : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)

theorem weight_measurable (G : StepGeometry) (M : ℕ) (β u : ℝ) (P : Finset (Site l l)) (J : Finset
  (Bond l)) :
    Measurable (weight (n := n) G M β u P J) := by
  have hoff : ∀ e, MeasurableSet {q : Config (Site l l) n | Off G.rStar u J q e} := by
    intro e
    have : {q : Config (Site l l) n | Off G.rStar u J q e} = ⋃ f : Bond 0, {q | tb l f ∈ J ∧
        u * Real.exp (bondDist (liftSite e.1, e.2) f / G.rStar) < ‖bondDiff q (tb l f)‖} := by
      ext q; simp [Off, unfold_diff]
    rw [this]
    refine MeasurableSet.iUnion fun f => ?_
    by_cases hf : tb l f ∈ J
    · simpa [hf] using measurableSet_lt measurable_const (measurable_norm_diff (tb l f))
    · simp [hf]
  have hr : Measurable (removed (n := n) G M u J) := by
    unfold removed
    refine Measurable.add ?_ ?_
    · exact Finset.measurable_sum _ fun e _ => (((measurable_norm_diff e).pow_const 2).div_const
      2).sub
        ((measurable_norm_diff e).const_mul _)
    · refine Finset.measurable_sum _ fun e _ => Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_le (measurable_norm_diff e) measurable_const).inter (hoff e)
      · exact (((measurable_norm_diff e).pow_const 2).const_mul _).div_const _
  unfold weight
  refine Measurable.ite ?_ (Real.measurable_exp.comp (hr.const_mul β).neg) measurable_const
  by_cases hS : Shape M P J
  · simp only [hS, true_and]
    have : {q : Config (Site l l) n | ∀ e ∈ J, u < ‖bondDiff q e‖} = ⋂ e ∈ J, {q | u < ‖bondDiff q
      e‖} := by
      ext; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun e _ => measurableSet_lt measurable_const
      (measurable_norm_diff e)
  · simp [hS]

/-! ### The support is connected -/

theorem natAbs_cast_le (a : ℤ) : ((a : ZMod l)).valMinAbs.natAbs ≤ a.natAbs := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact le_of_eq rfl
  · have : NeZero l := ⟨hl.ne'⟩
    exact ZMod.natAbs_min_of_le_div_two l _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)

theorem siteDist_vec (x : Site l l) (a b : ℤ) : siteDist (x + vec l a b) x ≤ a.natAbs + b.natAbs :=
  by
  simp only [siteDist, vec, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  exact add_le_add (natAbs_cast_le a) (natAbs_cast_le b)

theorem siteDist_comm (x y : Site l l) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub y.1, ← neg_sub y.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

/-- one lattice step inside `P` -/
def Hop (P : Finset (Site l l)) (a b : Site l l) : Prop := b ∈ P ∧ siteDist a b ≤ 1

theorem box_hop {M : ℕ} {P : Finset (Site l l)} {x : Site l l} (h : box M x ⊆ P) {y : Site l l} (hy
  : y ∈ box M x) :
    Relation.ReflTransGen (Hop P) x y ∧ Relation.ReflTransGen (Hop P) y x := by
  have hb : ∀ a b : ℤ, |a| ≤ M → |b| ≤ M → x + vec l a b ∈ P := fun a b h1 h2 => h (mem_box.mpr ⟨a,
    b, h1, h2, rfl⟩)
  -- one step
  have key : ∀ a b c d : ℤ, |a| ≤ M → |b| ≤ M → |c| ≤ M → |d| ≤ M → (c - a).natAbs + (d - b).natAbs
    ≤ 1 →
      Hop P (x + vec l a b) (x + vec l c d) ∧ Hop P (x + vec l c d) (x + vec l a b) := by
    intro a b c d h1 h2 h3 h4 h5
    have e : x + vec l c d = (x + vec l a b) + vec l (c - a) (d - b) := by
      rw [add_assoc, vec_add]
      simp
    have : siteDist (x + vec l c d) (x + vec l a b) ≤ 1 := by
      rw [e]
      exact (siteDist_vec _ _ _).trans h5
    exact ⟨⟨hb _ _ h3 h4, by rwa [siteDist_comm]⟩, ⟨hb _ _ h1 h2, this⟩⟩
  have row : ∀ k : ℕ, ∀ a : ℤ, a.natAbs = k → |a| ≤ M → Relation.ReflTransGen (Hop P) x (x + vec l a
    0) ∧
      Relation.ReflTransGen (Hop P) (x + vec l a 0) x := by
    intro k
    induction k with
    | zero => intro a ha _; obtain rfl : a = 0 := by omega
              rw [vec_zero, add_zero]; exact ⟨.refl, .refl⟩
    | succ k ih =>
      intro a ha hM
      obtain ⟨c, hc1, hc2⟩ : ∃ c : ℤ, c.natAbs = k ∧ (a - c).natAbs = 1 := by
        rcases le_total 0 a with h | h
        · exact ⟨a - 1, by omega, by omega⟩
        · exact ⟨a + 1, by omega, by omega⟩
      have hcM : |c| ≤ M := by rw [Int.abs_eq_natAbs] at hM ⊢; omega
      obtain ⟨i1, i2⟩ := ih c hc1 hcM
      obtain ⟨j1, j2⟩ := key c 0 a 0 hcM (by simp) hM (by simp) (by simp [hc2])
      exact ⟨i1.tail j1, i2.head j2⟩
  have col : ∀ k : ℕ, ∀ a b : ℤ, b.natAbs = k → |a| ≤ M → |b| ≤ M → Relation.ReflTransGen (Hop P) x
    (x + vec l a b) ∧
      Relation.ReflTransGen (Hop P) (x + vec l a b) x := by
    intro k
    induction k with
    | zero => intro a b hb' h1 _; obtain rfl : b = 0 := by omega
              exact row _ a rfl h1
    | succ k ih =>
      intro a b ha h1 hM
      obtain ⟨c, hc1, hc2⟩ : ∃ c : ℤ, c.natAbs = k ∧ (b - c).natAbs = 1 := by
        rcases le_total 0 b with h | h
        · exact ⟨b - 1, by omega, by omega⟩
        · exact ⟨b + 1, by omega, by omega⟩
      have hcM : |c| ≤ M := by rw [Int.abs_eq_natAbs] at hM ⊢; omega
      obtain ⟨i1, i2⟩ := ih a c hc1 h1 hcM
      obtain ⟨j1, j2⟩ := key a c a b h1 hcM h1 hM (by simp [hc2])
      exact ⟨i1.tail j1, i2.head j2⟩
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp hy
  exact col _ a b rfl h1 h2

theorem near_hop {M : ℕ} (hM : 1 ≤ M) {P : Finset (Site l l)} {e : Bond l} (h : near M e ⊆ P) {x y :
  Site l l}
    (hx : x ∈ near M e) (hy : y ∈ near M e) : Relation.ReflTransGen (Hop P) x y := by
  have h1 : box M e.1 ⊆ P := Finset.subset_union_left.trans h
  have h2 : box M e.tip ⊆ P := Finset.subset_union_right.trans h
  have ht := box_hop h1 (box_mono hM _ (tip_mem_box e))
  have c : ∀ z ∈ near M e, Relation.ReflTransGen (Hop P) e.1 z ∧ Relation.ReflTransGen (Hop P) z e.1
    := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact box_hop h1 hz
    · have := box_hop h2 hz
      exact ⟨ht.1.trans this.1, this.2.trans ht.2⟩
  exact (c x hx).2.trans (c y hy).1

theorem shape_connected {M : ℕ} (hM : 1 ≤ M) {P : Finset (Site l l)} {J : Finset (Bond l)} (h :
  Shape M P J) :
    IsConnectedSupport P := by
  obtain ⟨-, rfl, hl⟩ := h
  have hsub : ∀ e ∈ J, near M e ⊆ ballUnion M J := fun e he x hx => mem_ballUnion.mpr ⟨e, he, hx⟩
  intro x hx y hy
  obtain ⟨e, he, hxe⟩ := mem_ballUnion.mp hx
  obtain ⟨f, hf, hyf⟩ := mem_ballUnion.mp hy
  have key : ∀ g, Relation.ReflTransGen (Touch M J) e g → g ∈ J → ∀ z ∈ near M g,
      Relation.ReflTransGen (Hop (ballUnion M J)) x z := by
    intro g hg
    induction hg with
    | refl => exact fun _ z hz => near_hop hM (hsub e he) hxe hz
    | tail _ h ih =>
      intro hc z hz
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp h.2.2
      exact (ih h.1 w hw1).trans (near_hop hM (hsub _ hc) hw2 hz)
  exact key f (hl e he f hf) hf y hyf

theorem weight_active (G : StepGeometry) {M : ℕ} (hM : 1 ≤ M) (β u : ℝ) (P : Finset (Site l l)) (J :
  Finset (Bond l))
    (q : Config (Site l l) n) (h : weight G M β u P J q ≠ 0) :
    J.Nonempty ∧ bondSites J ⊆ P ∧ IsConnectedSupport P ∧ ∀ e ∈ J, u < ‖bondDiff q e‖ := by
  unfold weight at h
  split_ifs at h with hS
  · refine ⟨hS.1.1, ?_, shape_connected hM hS.1, hS.2⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx <;> obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    · exact (mem_innerBonds.mp (hS.1.2.1 ▸ sub_innerBonds J he)).1
    · exact (mem_innerBonds.mp (hS.1.2.1 ▸ sub_innerBonds J he)).2
  · exact absurd rfl h

end SigmaModel.InitialSquare
