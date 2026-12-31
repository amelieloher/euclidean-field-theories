module

public import SigmaModel.Proofs.Del.FinalHistories.Bias
public import SigmaModel.Proofs.Hist.LocalAgreement.Coverage
import SigmaModel.Proofs.Hist.Log.Tools

/-!
# The reciprocally weighted deletion form of a density with localised increments

Used for `DelFinalHistories` (l.del.final, P2:L3816–3819): if deleting a history `g` changes
`h` by at most `K e^{-α d_o(g)}`, then `D_{1/t}(h) ≤ K² m Σ_y e^{-α dist(o,y)}`, where `m`
bounds the first coverage moment.
-/

public section

open MeasureTheory

namespace SigmaModel.DelFinalHistories

open Hist Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

/-- The weight of a slot in a coverage sum: `e^{f}` of the shape, if the word meets `y`. -/
private def slot (f : Shape J d.budget → ℝ) (y : Site R R) : Unit ⊕ d.Word → ℝ :=
  Sum.elim (fun _ => 0) fun g => if y ∈ g.sites then Real.exp (f g.1) else 0

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem slot_nonneg (f : Shape J d.budget → ℝ) (y : Site R R) (a : Unit ⊕ d.Word) :
    0 ≤ slot f y a := by
  rcases a with u | g
  · exact le_rfl
  · unfold slot
    dsimp only [Sum.elim_inr]
    split
    exacts [(Real.exp_pos _).le, le_rfl]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem integrable_slot (f : Shape J d.budget → ℝ) (y : Site R R) (j : J)
    (μ : Measure d.Collection) [IsFiniteMeasure μ] :
    Integrable (fun γ => slot f y (γ j)) μ := by
  have hm : Measurable (slot (d := d) f y) :=
    measurable_const.sumElim (HistoryLocalAgreement.measurable_shape d fun s =>
      if y ∈ s.1.biUnion (fun j => (d.rules j).patch) then Real.exp (f s) else 0)
  obtain ⟨M, hM⟩ := Finite.exists_le fun s : Shape J d.budget => Real.exp (f s)
  refine Integrable.of_bound (hm.comp (measurable_pi_apply j)).aestronglyMeasurable
    (max M 0) (.of_forall fun γ => ?_)
  rw [Real.norm_of_nonneg (slot_nonneg f y _)]
  rcases γ j with u | g
  · exact le_max_right _ _
  · unfold slot
    dsimp only [Sum.elim_inr]
    split
    exacts [(hM g.1).trans (le_max_left _ _), le_max_right _ _]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem moment_one (E : Set d.Word) (r : State X Y n) (y : Site R R) :
    d.moment E r y 1 = ∫ γ, ∑ j : J,
      slot (fun s => (s.count : ℝ) +
        setDiameter (s.1.biUnion fun j => (d.rules j).patch)) y (γ j) ∂d.π E r := by
  unfold StepData.moment
  refine integral_congr_ae (.of_forall fun γ => ?_)
  simp only [one_mul, Real.rpow_one]
  unfold members
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h : γ j with u | g
  · simp [slot]
  · simp only [Sum.isRight_inr, ite_true, slot, Sum.elim_inr]
    rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- A member of a valid collection covers at least one site. -/
theorem sites_nonempty (hd : RuleProperties d C P c₀ cPath) {γ : d.Collection}
    (hγ : Collection.Valid d.cap γ) {j : J} {g : d.Word} (hj : γ j = Sum.inr g) :
    g.sites.Nonempty := by
  obtain ⟨hg, hjg, -⟩ := hγ.1 j g hj
  have hj1 : j ∈ g.1.1 := by
    rw [hg.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨j, hjg, Finset.mem_insert_self _ _⟩
  obtain ⟨x, hx⟩ := (hd.moving j).1
  exact ⟨x, Finset.mem_biUnion.mpr ⟨j, hj1, (hd.locality j).1 hx⟩⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- P2:L3816–3819. -/
theorem inverseForm_le (hd : RuleProperties d C P c₀ cPath) (E : Set d.Word) (r : State X Y n)
    [IsProbabilityMeasure (d.π E r)] (hae : ∀ᵐ γ ∂d.π E r, d.active E r γ)
    {α u K m : ℝ} (hu : 0 ≤ u) (huα : u ≤ α) (hu1 : u ≤ 1) (o : Site R R)
    (h : d.Collection → ℝ)
    (hdel : ∀ γ j g, d.active E r γ → γ j = Sum.inr g →
      |h γ - h (Collection.erase γ j)| ≤ K * Real.exp (-α * setDistance {o} g.sites))
    (hm : ∀ y, d.moment E r y 1 ≤ m) :
    d.form E r (fun g => (spatialWeight d o u g)⁻¹) (fun γ => (h γ : ℂ)) ≤
      K ^ 2 * m * ∑ y : Site R R, Real.exp (-α * siteDist o y) := by
  classical
  let f : Shape J d.budget → ℝ := fun s =>
    u * setDiameter (s.1.biUnion fun j => (d.rules j).patch)
  let S : d.Collection → ℝ := fun γ =>
    K ^ 2 * ∑ y : Site R R, Real.exp (-α * siteDist o y) * ∑ j, slot f y (γ j)
  have hsi (y : Site R R) : Integrable (fun γ => ∑ j, slot f y (γ j)) (d.π E r) :=
    integrable_finsetSum _ fun j _ => integrable_slot f y j _
  have hSi : Integrable S (d.π E r) :=
    (integrable_finsetSum _ fun y _ => (hsi y).const_mul _).const_mul _
  have hpt : ∀ᵐ γ ∂d.π E r, deletionSquares (fun g => (spatialWeight d o u g)⁻¹)
      (fun γ => (h γ : ℂ)) γ ≤ S γ := by
    refine hae.mono fun γ hγ => ?_
    unfold deletionSquares
    dsimp only [S]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have hS0 : 0 ≤ ∑ y : Site R R,
        K ^ 2 * (Real.exp (-α * siteDist o y) * slot f y (γ j)) :=
      Finset.sum_nonneg fun y _ =>
        mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (slot_nonneg _ _ _))
    rcases hj : γ j with a | g
    · simpa [hj] using hS0
    simp only [Sum.elim_inr]
    have hne := sites_nonempty hd hγ.2.1 hj
    obtain ⟨y₀, hy₀, hmin⟩ : ∃ y₀ ∈ g.sites, setDistance {o} g.sites = siteDist o y₀ := by
      have hp : (({o} : Finset (Site R R)) ×ˢ g.sites).Nonempty :=
        (Finset.singleton_nonempty o).product hne
      unfold setDistance
      rw [dite_eq_left hp]
      obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.exists_mem_eq_inf' hp
        (fun xy : Site R R × Site R R => siteDist xy.1 xy.2)
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
      rw [Finset.mem_singleton] at ha
      subst ha
      exact ⟨b, hb, he⟩
    have hsup : g.sites.sup (siteDist o) ≤ siteDist o y₀ + setDiameter g.sites := by
      refine Finset.sup_le fun z hz => (CompactLocalCentres.siteDist_triangle o y₀ z).trans ?_
      refine Nat.add_le_add_left ?_ _
      exact (Finset.le_sup (f := fun z => siteDist y₀ z) hz).trans
        (Finset.le_sup (f := fun x => g.sites.sup fun z => siteDist x z) hy₀)
    have hw : (spatialWeight d o u g)⁻¹ ≤
        Real.exp (α * siteDist o y₀) * Real.exp (u * setDiameter g.sites) := by
      unfold spatialWeight
      rw [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp, neg_mul, neg_neg]
      have h1 : ((g.sites.sup (siteDist o) : ℕ) : ℝ) ≤
          (siteDist o y₀ : ℝ) + setDiameter g.sites := by exact_mod_cast hsup
      have h2 := mul_le_mul_of_nonneg_left h1 hu
      have h3 := mul_le_mul_of_nonneg_right huα (Nat.cast_nonneg (α := ℝ) (siteDist o y₀))
      linarith
    have hΔ := hdel γ j g hγ hj
    rw [hmin] at hΔ
    have hΔ2 : ‖(h γ : ℂ) - (h (Collection.erase γ j) : ℂ)‖ ^ 2 ≤
        (K * Real.exp (-α * siteDist o y₀)) ^ 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    refine (mul_le_mul hw hΔ2 (sq_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
    have e : Real.exp (α * siteDist o y₀) * Real.exp (u * setDiameter g.sites) *
        (K * Real.exp (-α * siteDist o y₀)) ^ 2 =
        K ^ 2 * (Real.exp (-α * siteDist o y₀) * Real.exp (u * setDiameter g.sites)) := by
      have : Real.exp (α * siteDist o y₀) * Real.exp (-α * siteDist o y₀) = 1 := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      linear_combination
        K ^ 2 * Real.exp (u * setDiameter g.sites) * Real.exp (-α * siteDist o y₀) * this
    rw [e]
    have hs : Real.exp (u * setDiameter g.sites) = slot f y₀ (Sum.inr g) := by
      unfold slot
      rw [Sum.elim_inr, ite_eq_left hy₀]
      rfl
    rw [hs]
    exact Finset.single_le_sum
      (f := fun y => K ^ 2 * (Real.exp (-α * siteDist o y) * slot f y (Sum.inr g)))
      (fun y _ => mul_nonneg (sq_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (slot_nonneg _ _ _))) (Finset.mem_univ y₀)
  have hcov (y : Site R R) : (∫ γ, ∑ j, slot f y (γ j) ∂d.π E r) ≤ m := by
    refine le_trans ?_ (hm y)
    rw [moment_one]
    refine integral_mono (hsi y) (integrable_finsetSum _ fun j _ => integrable_slot _ y j _)
      fun γ => Finset.sum_le_sum fun j _ => ?_
    rcases γ j with a | g
    · exact le_rfl
    unfold slot
    dsimp only [Sum.elim_inr]
    split
    swap
    · exact le_rfl
    refine Real.exp_le_exp.2 ?_
    dsimp only [f]
    change u * (setDiameter g.sites : ℝ) ≤ (g.1.count : ℝ) + setDiameter g.sites
    have h1 := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (setDiameter g.sites)) hu1
    linarith [Nat.cast_nonneg (α := ℝ) g.1.count]
  rw [form_eq]
  refine (integral_mono_of_nonneg (.of_forall fun γ => ?_) hSi hpt).trans ?_
  · refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
    rcases γ j with a | g
    exacts [le_rfl, (inv_pos.2 (Real.exp_pos _)).le]
  dsimp only [S]
  rw [integral_const_mul, integral_finsetSum _ fun y _ => (hsi y).const_mul _, mul_assoc,
    Finset.mul_sum (a := m)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (sq_nonneg _)
  rw [integral_const_mul, mul_comm m]
  exact mul_le_mul_of_nonneg_left (hcov y) (Real.exp_pos _).le

end
end SigmaModel.DelFinalHistories
