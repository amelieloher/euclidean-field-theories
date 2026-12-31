module

public import Phi44Eps.Proofs.Foundations.HeatBath.Law
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# The conditional expectation given the other spins

Paper `paper/phi44eps.tex`, lines 9342–9346. For the finite Ising law the conditional expectation of a function given `φ_{≠x}` is, at every configuration, the resampling of the spin
at `x` (`condExp_spinField`). So the Dirichlet form of the heat-bath dynamics is a finite sum (`heatBathForm_eq`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.HeatBath

open Signs

variable {X : Type*} [Fintype X] [DecidableEq X] {b : ℝ} {J : Matrix X X ℝ}

/-- Every measurable function lies in every `Lᵖ` of the law. -/
theorem memLp_law (J : Matrix X X ℝ) (h : X → ℝ) (hb : 0 < b) {F : (X → ℝ) → ℝ} (hF : Measurable F) (p : ℝ≥0∞) : MemLp F p (ferroLaw ⊤ b J h) := by
  have := isProbabilityMeasure_ferroLaw_top b J h
  refine MemLp.of_bound hF.aestronglyMeasurable (∑ σ, ‖F (spinField b σ)‖) ((ae_law_iff J h hb).2 fun σ => ?_)
  exact Finset.single_le_sum (f := fun σ => ‖F (spinField b σ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ σ)

/-- The resampling as a function of the field. -/
private noncomputable def fieldResample (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) (F : (X → ℝ) → ℝ) (φ : X → ℝ) : ℝ :=
  (1 + Real.tanh (√b * ((bondMatrix J *ᵥ φ) x + h x))) / 2 * F (Function.update φ x (√b)) +
    (1 - (1 + Real.tanh (√b * ((bondMatrix J *ᵥ φ) x + h x))) / 2) * F (Function.update φ x (-√b))

private theorem fieldResample_spinField (h : X → ℝ) (x : X) (F : (X → ℝ) → ℝ) (σ : X → Bool) :
    fieldResample b J h x F (spinField b σ) = resample b J h x (fun σ => F (spinField b σ)) σ := by
  simp only [resample, spinField_update, fieldResample, plusProb, spinValue, ite_true, Bool.false_eq_true, ite_false]

private theorem fieldResample_update (h : X → ℝ) (x : X) (F : (X → ℝ) → ℝ) (φ : X → ℝ) : fieldResample b J h x F (Function.update φ x 0) = fieldResample b J h x F φ := by
  have h1 : (bondMatrix J *ᵥ Function.update φ x 0) x = (bondMatrix J *ᵥ φ) x := by
    conv_rhs => rw [← Function.update_eq_self x φ, mulVec_update, bondMatrix_self, zero_mul, add_zero]
  simp only [fieldResample, h1, Function.update_idem]

private theorem measurable_fieldResample (h : X → ℝ) (x : X) {F : (X → ℝ) → ℝ} (hF : Measurable F) : Measurable (fieldResample b J h x F) := by
  have hp : Measurable fun φ : X → ℝ => (1 + Real.tanh (√b * ((bondMatrix J *ᵥ φ) x + h x))) / 2 := by
    have h1 : Continuous fun φ : X → ℝ => (bondMatrix J *ᵥ φ) x := (continuous_apply x).comp (continuous_const.matrix_mulVec continuous_id)
    exact ((continuous_const.add (continuous_tanh.comp (continuous_const.mul (h1.add continuous_const)))).div_const 2).measurable
  have hu (s : ℝ) : Measurable fun φ : X → ℝ => F (Function.update φ x s) := hF.comp (measurable_update'.comp (measurable_id.prodMk measurable_const))
  exact (hp.mul (hu _)).add ((measurable_const.sub hp).mul (hu _))

/-- It is measurable with respect to the other spins. -/
private theorem measurable_others (h : X → ℝ) (x : X) {F : (X → ℝ) → ℝ} (hF : Measurable F) : Measurable[othersSigma x] (fieldResample b J h x F) := by
  let r : (X → ℝ) → {y // y ≠ x} → ℝ := fun φ y => φ y
  let e : ({y // y ≠ x} → ℝ) → X → ℝ := fun ψ y => if hy : y ≠ x then ψ ⟨y, hy⟩ else 0
  have he : Measurable e := by
    refine Measurable.of_eval fun y => ?_
    by_cases hy : y ≠ x
    · simpa only [e, hy, ne_eq, not_false_eq_true, dite_true] using measurable_pi_apply _
    · simpa only [e, hy, dite_false] using measurable_const
  have h1 : fieldResample b J h x F = (fieldResample b J h x F ∘ e) ∘ r := by
    funext φ
    rw [Function.comp_apply, Function.comp_apply, ← fieldResample_update]
    congr 1
    funext y
    by_cases hy : y = x
    · subst hy; simp [e]
    · simp [e, r, hy]
  rw [h1]
  exact ((measurable_fieldResample h x hF).comp he).comp (comap_measurable r)

/-- **The conditional expectation given the other spins** (line 9342) is the resampling. -/
theorem condExp_spinField (hb : 0 < b) (hJ : J.IsSymm) (h : X → ℝ) (x : X) {F : (X → ℝ) → ℝ} (hF : Measurable F) (σ : X → Bool) :
    (ferroLaw ⊤ b J h)[F | othersSigma x] (spinField b σ) = resample b J h x (fun σ => F (spinField b σ)) σ := by
  have := isProbabilityMeasure_ferroLaw_top b J h
  have h1 : fieldResample b J h x F =ᵐ[ferroLaw ⊤ b J h] (ferroLaw ⊤ b J h)[F | othersSigma x] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (othersSigma_le x) (integrable_ferroLaw_top b J h F) (fun s _ _ => (integrable_ferroLaw_top b J h _).integrableOn)
      (fun s hs _ => ?_) (measurable_others h x hF).stronglyMeasurable.aestronglyMeasurable
    have hs' := othersSigma_le x s hs
    rw [← integral_indicator hs', ← integral_indicator hs', integral_law, integral_law]
    let g : (X → Bool) → ℝ := fun σ => s.indicator 1 (spinField b σ)
    have hg : resample b J h x g = g := by
      refine resample_of_forall b J h x fun σ u => ?_
      obtain ⟨t, _, rfl⟩ := hs
      have hr : (fun y : {y // y ≠ x} => spinField b (Function.update σ x u) y) = fun y : {y // y ≠ x} => spinField b σ y := by
        funext y
        rw [spinField_update, Function.update_of_ne y.2]
      have hm : spinField b (Function.update σ x u) ∈ (fun (φ : X → ℝ) (y : {y // y ≠ x}) => φ y) ⁻¹' t ↔
          spinField b σ ∈ (fun (φ : X → ℝ) (y : {y // y ≠ x}) => φ y) ⁻¹' t := by
        rw [Set.mem_preimage, Set.mem_preimage, hr]
      change Set.indicator _ 1 _ = Set.indicator _ 1 _
      by_cases hc : spinField b σ ∈ (fun (φ : X → ℝ) (y : {y // y ≠ x}) => φ y) ⁻¹' t
      · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (hm.2 hc), Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem fun hc' => hc (hm.1 hc')]
    have hi (G : (X → ℝ) → ℝ) (σ : X → Bool) : s.indicator G (spinField b σ) = G (spinField b σ) * g σ := by
      by_cases hc : spinField b σ ∈ s <;> simp [g, hc]
    simp only [hi, fieldResample_spinField]
    rw [sum_gibbs_resample_symm h hJ, hg]
  rw [← of_ae_law J h hb h1 σ, fieldResample_spinField]

/-- The Dirichlet form (e.heatbath.form, line 9346) as a finite sum. -/
theorem heatBathForm_eq (hb : 0 < b) (hJ : J.IsSymm) (h : X → ℝ) {F : (X → ℝ) → ℝ} (hF : Measurable F) :
    heatBathForm (ferroLaw ⊤ b J h) F = ∑ x, ∑ σ, gibbs b J h σ * (F (spinField b σ) - resample b J h x (fun σ => F (spinField b σ)) σ) ^ 2 := by
  have := isProbabilityMeasure_ferroLaw_top b J h
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [condVar, integral_condExp (othersSigma_le x), integral_law]
  exact Finset.sum_congr rfl fun σ _ => by simp only [Pi.pow_apply, Pi.sub_apply, condExp_spinField hb hJ h x hF]

end Phi44Eps.Proofs.HeatBath
