module

public import SigmaModel.Statements.Obs.Density
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Obs.EdgeLift.Forms
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# InitialDensity (L1096–L1103)
Component weights on any quotient lattice. Adapted from the project's
earlier development.
-/

@[expose] public section

open MeasureTheory
open scoped Classical
open SigmaModel.LocSiteSums

namespace SigmaModel.InitialGeneral

variable {n : ℕ} {G : Type} [AddCommGroup G] {T : Periods G}

local instance : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)

def vec (T : Periods G) (a b : ℤ) : G := T.proj ![a,b]

theorem vec_zero : vec T 0 0 = 0 := by
  unfold vec
  rw [show (![0,0] : Lattice) = 0 by ext i; fin_cases i <;> rfl, map_zero]

theorem vec_add (a b c d : ℤ) : vec T a b + vec T c d = vec T (a+c) (b+d) := by
  rw [vec, vec, vec, ← map_add]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem step_eq_vec (i : Fin 2) :
    T.step i = vec T (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) := by
  fin_cases i <;> simp only [Periods.step, vec, unitStep] <;> congr 1 <;>
    ext k <;> fin_cases k <;> simp

def tb (T : Periods G) (e : Bond 0) : EdgeOf G := (T.proj (toLattice e.1), e.2)

theorem tb_tip (e : Bond 0) : T.tip (tb T e) = T.proj (toLattice e.tip) :=
  (planeTip_proj T e).symm

theorem extend_diff (q : Config G n) (f : Bond 0) :
    bondDiff (T.extend q) f = T.diff q (tb T f) := by
  simp only [bondDiff, Periods.extend, Periods.diff, tb_tip]
  rfl

/-- the box of radius `M` -/
noncomputable def box (T : Periods G) (M : ℕ) (x : G) : Finset (G) :=
  (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).image fun s => x + vec T s.1 s.2

theorem mem_box {M : ℕ} {x y : G} :
    y ∈ box T M x ↔ ∃ a b : ℤ, |a| ≤ M ∧ |b| ≤ M ∧ y = x + vec T a b := by
  simp only [box, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists, abs_le]
  constructor
  · rintro ⟨a, b, ⟨h1, h2⟩, rfl⟩; exact ⟨a, b, h1, h2, rfl⟩
  · rintro ⟨a, b, h1, h2, rfl⟩; exact ⟨a, b, ⟨h1, h2⟩, rfl⟩

theorem self_mem_box (M : ℕ) (x : G) : x ∈ box T M x :=
  mem_box.mpr ⟨0, 0, by simp, by simp, by simp [vec_zero]⟩

theorem box_symm {M : ℕ} {x y : G} (h : y ∈ box T M x) : x ∈ box T M y := by
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp h
  exact mem_box.mpr ⟨-a, -b, by simpa, by simpa, by rw [add_assoc, vec_add]; simp [vec_zero]⟩

theorem box_trans {M N : ℕ} {x y z : G} (h : y ∈ box T M x) (h' : z ∈ box T N y) : z ∈ box T (M + N)
  x := by
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp h
  obtain ⟨c, d, h3, h4, rfl⟩ := mem_box.mp h'
  refine mem_box.mpr ⟨a + c, b + d, ?_, ?_, by rw [add_assoc, vec_add]⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add h1 h3)
  · push_cast; exact (abs_add_le _ _).trans (add_le_add h2 h4)

theorem box_mono {M N : ℕ} (h : M ≤ N) (x : G) : box T M x ⊆ box T N x := by
  intro y hy
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp hy
  exact mem_box.mpr ⟨a, b, h1.trans (by exact_mod_cast h), h2.trans (by exact_mod_cast h), rfl⟩

theorem card_box_le (M : ℕ) (x : G) : (box T M x).card ≤ (2 * M + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc, sq]
  have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [this]

theorem tip_mem_box (e : EdgeOf G) : (T.tip e) ∈ box T 1 e.1 := by
  refine mem_box.mpr ⟨if e.2 = 0 then 1 else 0, if e.2 = 1 then 1 else 0, ?_, ?_, ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp
  · rw [Periods.tip, step_eq_vec]

/-- the two balls of one bond -/
noncomputable def near (T : Periods G) (M : ℕ) (e : EdgeOf G) : Finset (G) := box T M e.1 ∪ box T M
  (T.tip e)

theorem near_sub_box (M : ℕ) (e : EdgeOf G) : near T M e ⊆ box T (M + 1) e.1 := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact box_mono (Nat.le_succ _) _ h
  · have := box_trans (tip_mem_box e) h
    rwa [add_comm] at this

theorem base_mem_near (M : ℕ) (e : EdgeOf G) : e.1 ∈ near T M e := Finset.mem_union_left _
  (self_mem_box _ _)
theorem tip_mem_near (M : ℕ) (e : EdgeOf G) : (T.tip e) ∈ near T M e := Finset.mem_union_right _
  (self_mem_box _ _)

/-- the union of the balls of the assigned bonds -/
noncomputable def ballUnion (T : Periods G) (M : ℕ) (J : Finset (EdgeOf G)) : Finset (G) :=
  J.biUnion (near T M)

theorem mem_ballUnion {M : ℕ} {J : Finset (EdgeOf G)} {x : G} : x ∈ ballUnion T M J ↔ ∃ e ∈ J, x ∈
  near T M e := by
  simp [ballUnion]

/-- the bonds with both ends in `P` -/
noncomputable def innerBonds (T : Periods G) (P : Finset (G)) : Finset (EdgeOf G) := (P ×ˢ
  Finset.univ).filter fun e => (T.tip e) ∈ P

theorem mem_innerBonds {P : Finset (G)} {e : EdgeOf G} : e ∈ innerBonds T P ↔ e.1 ∈ P ∧ (T.tip e) ∈
  P := by
  simp [innerBonds]

theorem sub_innerBonds {M : ℕ} (J : Finset (EdgeOf G)) : J ⊆ innerBonds T (ballUnion T M J) := fun e
  he =>
  mem_innerBonds.mpr ⟨mem_ballUnion.mpr ⟨e, he, base_mem_near _ _⟩, mem_ballUnion.mpr ⟨e, he,
    tip_mem_near _ _⟩⟩

/-! ### Touching bonds and connected sets of bonds -/

/-- the balls of `a` and `b` intersect, both assigned -/
def Touch (T : Periods G) (M : ℕ) (J : Finset (EdgeOf G)) (a b : EdgeOf G) : Prop := a ∈ J ∧ b ∈ J ∧
  ¬ Disjoint (near T M a) (near T M b)

/-- connected by intersections of the balls (L1097) -/
def Linked (T : Periods G) (M : ℕ) (J : Finset (EdgeOf G)) : Prop := ∀ e ∈ J, ∀ f ∈ J,
  Relation.ReflTransGen (Touch T M J) e f

theorem Touch.symm {M : ℕ} {J : Finset (EdgeOf G)} {a b : EdgeOf G} (h : Touch T M J a b) : Touch T
  M J b a :=
  ⟨h.2.1, h.1, fun h' => h.2.2 h'.symm⟩

/-! ### The weights -/

/-- the square of `e` is switched off by a bond over `J` -/
def Off (T : Periods G) (R u : ℝ) (J : Finset (EdgeOf G)) (q : Config (G) n) (e : EdgeOf G) : Prop
  :=
  ∃ f : Bond 0, tb T f ∈ J ∧ u * Real.exp (bondDist (toPlane (T.lift e.1), e.2) f / R) < ‖bondDiff
    (T.extend q) f‖

/-- energy removed by the bonds of `J` -/
noncomputable def removed (T : Periods G) (S : StepGeometry) (M : ℕ) (u : ℝ) (J : Finset (EdgeOf G))
  (q : Config (G) n) : ℝ :=
  ∑ e ∈ J, (‖T.diff q e‖ ^ 2 / 2 - S.dStar * u * ‖T.diff q e‖) +
    ∑ e ∈ innerBonds T (ballUnion T M J),
      if ‖T.diff q e‖ ≤ u ∧ Off T S.rStar u J q e then (1 - S.c₀) * ‖T.diff q e‖ ^ 2 / 2 else 0

/-- the shape of a label -/
def Shape (T : Periods G) (M : ℕ) (P : Finset (G)) (J : Finset (EdgeOf G)) : Prop :=
  J.Nonempty ∧ P = ballUnion T M J ∧ Linked T M J

/-- The signed weights of level zero (L1096-L1103). -/
noncomputable def weight (T : Periods G) (S : StepGeometry) (M : ℕ) (β u : ℝ) : WeightFamily ℝ n G
  := fun P J q =>
  if Shape T M P J ∧ ∀ e ∈ J, u < ‖T.diff q e‖ then Real.exp (-(β * removed T S M u J q)) else 0

/-- The weight depends only on the chords of the bonds inside the support. -/
theorem weight_congr (S : StepGeometry) (M : ℕ) (β u : ℝ) {P : Finset (G)} {J : Finset (EdgeOf G)}
    {q q' : Config (G) n} (h : ∀ e ∈ innerBonds T P, ‖T.diff q e‖ = ‖T.diff q' e‖) :
    weight T S M β u P J q = weight T S M β u P J q' := by
  unfold weight
  by_cases hS : Shape T M P J
  · have hJ : ∀ e ∈ J, ‖T.diff q e‖ = ‖T.diff q' e‖ := fun e he => h e (hS.2.1 ▸ sub_innerBonds J
    he)
    have h1 : (∀ e ∈ J, u < ‖T.diff q e‖) ↔ ∀ e ∈ J, u < ‖T.diff q' e‖ :=
      forall₂_congr fun e he => by rw [hJ e he]
    have hoff : ∀ e, Off T S.rStar u J q e ↔ Off T S.rStar u J q' e := fun e =>
      exists_congr fun f => and_congr_right fun hf => by rw [extend_diff, extend_diff, hJ _ hf]
    have h2 : removed T S M u J q = removed T S M u J q' := by
      unfold removed
      congr 1
      · exact Finset.sum_congr rfl fun e he => by rw [hJ e he]
      · exact Finset.sum_congr rfl fun e he => by rw [h e (hS.2.1 ▸ he), hoff]
    simp only [h1, h2]
  · rw [ite_eq_right fun h => hS h.1, ite_eq_right fun h => hS h.1]

theorem weight_local (S : StepGeometry) (M : ℕ) (β u : ℝ) (P : Finset (G)) (J : Finset (EdgeOf G)) :
    DependsOn (weight (n := n) T S M β u P J) (P : Set (G)) := fun q q' h =>
  weight_congr S M β u fun e he => by
    rw [Periods.diff, Periods.diff, h _ (mem_innerBonds.mp he).1, h _ (mem_innerBonds.mp he).2]

theorem weight_invariant (S : StepGeometry) (M : ℕ) (β u : ℝ) (P : Finset (G)) (J : Finset (EdgeOf
  G))
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (G) n) :
    weight T S M β u P J (rotConfig g q) = weight T S M β u P J q :=
  weight_congr S M β u fun e _ => by
    have : T.diff (rotConfig g q) e = g (T.diff q e) := by simp [Periods.diff, rotConfig, rotSpin]
    rw [this, g.norm_map]

theorem measurable_norm_diff (e : EdgeOf G) : Measurable fun q : Config (G) n => ‖T.diff q e‖ := by
  have := measurable_pi_apply (X := fun _ : G => Sph n)
  unfold Periods.diff
  exact ((measurable_subtype_coe.comp (this (T.tip e))).sub (measurable_subtype_coe.comp (this
    e.1))).norm

theorem weight_measurable (S : StepGeometry) (M : ℕ) (β u : ℝ) (P : Finset (G)) (J : Finset (EdgeOf
  G)) :
    Measurable (weight (n := n) T S M β u P J) := by
  have hoff : ∀ e, MeasurableSet {q : Config (G) n | Off T S.rStar u J q e} := by
    intro e
    have : {q : Config (G) n | Off T S.rStar u J q e} = ⋃ f : Bond 0, {q | tb T f ∈ J ∧
        u * Real.exp (bondDist (toPlane (T.lift e.1), e.2) f / S.rStar) < ‖T.diff q (tb T f)‖} := by
      ext q; simp [Off, extend_diff]
    rw [this]
    refine MeasurableSet.iUnion fun f => ?_
    by_cases hf : tb T f ∈ J
    · simpa [hf] using measurableSet_lt measurable_const (measurable_norm_diff (T := T) (tb T f))
    · simp [hf]
  have hr : Measurable (removed (n := n) T S M u J) := by
    unfold removed
    refine Measurable.add ?_ ?_
    · exact Finset.measurable_sum _ fun e _ => (((measurable_norm_diff (T := T) e).pow_const
      2).div_const 2).sub
        ((measurable_norm_diff (T := T) e).const_mul _)
    · refine Finset.measurable_sum _ fun e _ => Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_le (measurable_norm_diff (T := T) e) measurable_const).inter (hoff e)
      · exact (((measurable_norm_diff (T := T) e).pow_const 2).const_mul _).div_const _
  unfold weight
  refine Measurable.ite ?_ (Real.measurable_exp.comp (hr.const_mul β).neg) measurable_const
  by_cases hS : Shape T M P J
  · simp only [hS, true_and]
    have : {q : Config (G) n | ∀ e ∈ J, u < ‖T.diff q e‖} = ⋂ e ∈ J, {q | u < ‖T.diff q e‖} := by
      ext; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun e _ => measurableSet_lt measurable_const
      (measurable_norm_diff (T := T) e)
  · simp [hS]

/-! ### The support is connected -/

theorem siteDist_vec (x : G) (a b : ℤ) :
    T.graphDist (x + vec T a b) x ≤ a.natAbs + b.natAbs := by
  rw [ObsLoads.graphDist_symm T]
  exact ObsLoads.graphDist_le T (z := ![a,b]) (by simp [vec])

private theorem adj_or_eq {x y : G} (h : T.graphDist x y ≤ 1) :
    T.Adj x y ∨ x = y := by
  obtain ⟨z, hz, hn⟩ := ObsLoads.graphDist_witness T x y
  have hzn : stepNorm z ≤ 1 := hn.trans_le h
  rcases Nat.eq_zero_or_pos (stepNorm z) with hzero | hp
  · have hz0 : z = 0 := by
      unfold stepNorm at hzero
      ext i
      fin_cases i <;> simp_all [Int.natAbs_eq_zero]
    right
    rw [hz0, map_zero] at hz
    exact (sub_eq_zero.mp hz.symm).symm
  · have h1 : stepNorm z = 1 := by omega
    rcases (ObsEdgeLift.stepNorm_eq_one z).mp h1 with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, Or.inl (by rw [Periods.step, hz]; abel)⟩
    · left
      refine ⟨0, Or.inr ?_⟩
      rw [map_neg] at hz
      have e := congrArg (fun z : G => -z) hz
      simp only [neg_neg, neg_sub] at e
      change x = y + T.proj (unitStep 0)
      rw [e]
      abel
    · exact Or.inl ⟨1, Or.inl (by rw [Periods.step, hz]; abel)⟩
    · left
      refine ⟨1, Or.inr ?_⟩
      rw [map_neg] at hz
      have e := congrArg (fun z : G => -z) hz
      simp only [neg_neg, neg_sub] at e
      change x = y + T.proj (unitStep 1)
      rw [e]
      abel

/-- one lattice step inside `P` -/
def Hop (T : Periods G) (P : Finset (G)) (a b : G) : Prop := b ∈ P ∧ T.graphDist a b ≤ 1

theorem box_hop {M : ℕ} {P : Finset (G)} {x : G} (h : box T M x ⊆ P) {y : G} (hy : y ∈ box T M x) :
    Relation.ReflTransGen (Hop T P) x y ∧ Relation.ReflTransGen (Hop T P) y x := by
  have hb : ∀ a b : ℤ, |a| ≤ M → |b| ≤ M → x + vec T a b ∈ P := fun a b h1 h2 => h (mem_box.mpr ⟨a,
    b, h1, h2, rfl⟩)
  -- one step
  have key : ∀ a b c d : ℤ, |a| ≤ M → |b| ≤ M → |c| ≤ M → |d| ≤ M → (c - a).natAbs + (d - b).natAbs
    ≤ 1 →
      Hop T P (x + vec T a b) (x + vec T c d) ∧ Hop T P (x + vec T c d) (x + vec T a b) := by
    intro a b c d h1 h2 h3 h4 h5
    have e : x + vec T c d = (x + vec T a b) + vec T (c - a) (d - b) := by
      rw [add_assoc, vec_add]
      simp
    have : T.graphDist (x + vec T c d) (x + vec T a b) ≤ 1 := by
      rw [e]
      exact (siteDist_vec (T := T) _ _ _).trans h5
    exact ⟨⟨hb _ _ h3 h4, by rwa [ObsLoads.graphDist_symm T]⟩, ⟨hb _ _ h1 h2, this⟩⟩
  have row : ∀ k : ℕ, ∀ a : ℤ, a.natAbs = k → |a| ≤ M → Relation.ReflTransGen (Hop T P) x (x + vec T
    a 0) ∧
      Relation.ReflTransGen (Hop T P) (x + vec T a 0) x := by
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
  have col : ∀ k : ℕ, ∀ a b : ℤ, b.natAbs = k → |a| ≤ M → |b| ≤ M → Relation.ReflTransGen (Hop T P)
    x (x + vec T a b) ∧
      Relation.ReflTransGen (Hop T P) (x + vec T a b) x := by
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

theorem near_hop {M : ℕ} (hM : 1 ≤ M) {P : Finset (G)} {e : EdgeOf G} (h : near T M e ⊆ P) {x y : G}
    (hx : x ∈ near T M e) (hy : y ∈ near T M e) : Relation.ReflTransGen (Hop T P) x y := by
  have h1 : box T M e.1 ⊆ P := Finset.subset_union_left.trans h
  have h2 : box T M (T.tip e) ⊆ P := Finset.subset_union_right.trans h
  have ht := box_hop h1 (box_mono hM _ (tip_mem_box e))
  have c : ∀ z ∈ near T M e, Relation.ReflTransGen (Hop T P) e.1 z ∧ Relation.ReflTransGen (Hop T P)
    z e.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact box_hop h1 hz
    · have := box_hop h2 hz
      exact ⟨ht.1.trans this.1, this.2.trans ht.2⟩
  exact (c x hx).2.trans (c y hy).1

theorem shape_connected {M : ℕ} (hM : 1 ≤ M) {P : Finset (G)} {J : Finset (EdgeOf G)} (h : Shape T M
  P J) :
    T.Connected P := by
  obtain ⟨-, rfl, hl⟩ := h
  have hsub : ∀ e ∈ J, near T M e ⊆ ballUnion T M J := fun e he x hx => mem_ballUnion.mpr ⟨e, he,
    hx⟩
  intro x hx y hy
  obtain ⟨e, he, hxe⟩ := mem_ballUnion.mp hx
  obtain ⟨f, hf, hyf⟩ := mem_ballUnion.mp hy
  have key : ∀ g, Relation.ReflTransGen (Touch T M J) e g → g ∈ J → ∀ z ∈ near T M g,
      Relation.ReflTransGen (Hop T (ballUnion T M J)) x z := by
    intro g hg
    induction hg with
    | refl => exact fun _ z hz => near_hop hM (hsub e he) hxe hz
    | tail _ h ih =>
      intro hc z hz
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp h.2.2
      exact (ih h.1 w hw1).trans (near_hop hM (hsub _ hc) hw2 hz)
  have hxy := key f (hl e he f hf) hf y hyf
  clear hy hyf key hx hxe hl hsub hf he
  induction hxy with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases adj_or_eq hstep.2 with h | rfl
    · exact ih.tail ⟨hstep.1, h⟩
    · exact ih

theorem weight_active (S : StepGeometry) {M : ℕ} (hM : 1 ≤ M) (β u : ℝ) (P : Finset (G)) (J : Finset
  (EdgeOf G))
    (q : Config (G) n) (h : weight T S M β u P J q ≠ 0) :
    J.Nonempty ∧ T.sites J ⊆ P ∧ T.Connected P ∧ ∀ e ∈ J, u < ‖T.diff q e‖ := by
  unfold weight at h
  split_ifs at h with hS
  · refine ⟨hS.1.1, ?_, shape_connected hM hS.1, hS.2⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx <;> obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    · exact (mem_innerBonds.mp (hS.1.2.1 ▸ sub_innerBonds J he)).1
    · exact (mem_innerBonds.mp (hS.1.2.1 ▸ sub_innerBonds J he)).2
  · exact absurd rfl h

end SigmaModel.InitialGeneral
