module

public import Phi44Eps.Defs.P1b.HeatBath
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Dirichlet form of the heat-bath dynamics as a quadratic form

Paper `paper/phi44eps.tex`, lines 9344–9346. The operator `energyOp 𝕜 μ = ∑ₓ (1 - 𝔼[· | φ_{≠x}])` on `L²(μ; 𝕜)` is bounded and positive; for `𝕜 = ℝ` it is `-𝓛`, and `𝓗(F) = ⟨F, -𝓛 F⟩`. The complex
version is used for the spectral theorem.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace Phi44Eps.Proofs.HeatBathForm

variable {X : Type*} {μ : Measure (X → ℝ)}

section Generic

variable (𝕜 : Type*) [RCLike 𝕜] (μ)

/-- The conditional expectation given the other spins, as an operator on `L²`. -/
@[expose] noncomputable def othersMean (x : X) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  (lpMeas 𝕜 𝕜 (othersSigma x) 2 μ).subtypeL ∘L condExpL2 𝕜 𝕜 (othersSigma_le x)

theorem norm_othersMean_le (x : X) (f : Lp 𝕜 2 μ) : ‖othersMean μ 𝕜 x f‖ ≤ ‖f‖ := norm_condExpL2_coe_le (othersSigma_le x) f

theorem inner_othersMean (x : X) (f g : Lp 𝕜 2 μ) : ⟪othersMean μ 𝕜 x f, g⟫_𝕜 = ⟪f, othersMean μ 𝕜 x g⟫_𝕜 := inner_condExpL2_left_eq_right (othersSigma_le x)

theorem inner_othersMean_self (x : X) (f : Lp 𝕜 2 μ) : ⟪othersMean μ 𝕜 x f, othersMean μ 𝕜 x f⟫_𝕜 = ⟪f, othersMean μ 𝕜 x f⟫_𝕜 :=
  inner_condExpL2_eq_inner_fun (othersSigma_le x) f _ (lpMeas.aestronglyMeasurable _)

/-- `∑ₓ (1 - 𝔼[· | φ_{≠x}])` on `L²`. -/
noncomputable def energyOp [Fintype X] : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ := ∑ x, (ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) - othersMean μ 𝕜 x)

theorem energyOp_apply [Fintype X] (f : Lp 𝕜 2 μ) : energyOp μ 𝕜 f = ∑ x, (f - othersMean μ 𝕜 x f) := by
  simp [energyOp]

theorem energyOp_isPositive [Fintype X] : (energyOp μ 𝕜).IsPositive := by
  refine ContinuousLinearMap.isPositive_sum _ fun x _ => ContinuousLinearMap.isPositive_def.2 ⟨fun f g => ?_, fun f => ?_⟩
  · change ⟪f - othersMean μ 𝕜 x f, g⟫_𝕜 = ⟪f, g - othersMean μ 𝕜 x g⟫_𝕜
    rw [inner_sub_left, inner_sub_right, inner_othersMean]
  · change 0 ≤ RCLike.re ⟪f - othersMean μ 𝕜 x f, f⟫_𝕜
    rw [inner_sub_left, map_sub, inner_self_eq_norm_sq, sub_nonneg, sq]
    exact (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_othersMean_le μ 𝕜 x f) (norm_nonneg _))

end Generic

theorem heatBathGenerator_eq [Fintype X] : heatBathGenerator μ = -energyOp μ ℝ := by
  rw [heatBathGenerator, energyOp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => (neg_sub _ _).symm

theorem norm_sq_eq_integral (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ φ, f φ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun φ => by simp [sq])

variable [IsProbabilityMeasure μ]

/-- The mean of the conditional variance as a quadratic form. -/
theorem integral_condVar_eq (x : X) {F : (X → ℝ) → ℝ} (hF : MemLp F 2 μ) :
    ∫ φ, condVar (othersSigma x) F μ φ ∂μ = ‖hF.toLp - othersMean μ ℝ x hF.toLp‖ ^ 2 := by
  rw [condVar, integral_condExp (othersSigma_le x), norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, Lp.coeFn_sub hF.toLp (othersMean μ ℝ x hF.toLp), hF.condExpL2_ae_eq_condExp (𝕜 := ℝ) (othersSigma_le x)] with φ h1 h2 h3
  rw [h2, Pi.pow_apply, Pi.sub_apply, Pi.sub_apply, h1, ← h3]
  rfl

/-- `𝓗(F) = ⟨F, -𝓛 F⟩` for a function `F` in `L²`. -/
theorem heatBathForm_eq_inner [Fintype X] {F : (X → ℝ) → ℝ} (hF : MemLp F 2 μ) : heatBathForm μ F = ⟪hF.toLp, energyOp μ ℝ hF.toLp⟫_ℝ := by
  rw [heatBathForm, energyOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_condVar_eq x hF, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, inner_othersMean_self, inner_othersMean]
  ring

theorem heatBathForm_coe [Fintype X] (f : Lp ℝ 2 μ) : heatBathForm μ f = ⟪f, energyOp μ ℝ f⟫_ℝ := by
  rw [heatBathForm_eq_inner (Lp.memLp f), Lp.toLp_coeFn]

/-- The mean of the conditional variance is the least square distance to the functions of the other spins. -/
theorem integral_condVar_le (x : X) {F G : (X → ℝ) → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (hGm : AEStronglyMeasurable[othersSigma x] G μ) :
    ∫ φ, condVar (othersSigma x) F μ φ ∂μ ≤ ∫ φ, (F φ - G φ) ^ 2 ∂μ := by
  have h1 : ∫ φ, (F φ - G φ) ^ 2 ∂μ = ‖hF.toLp - hG.toLp‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp, Lp.coeFn_sub hF.toLp hG.toLp] with φ h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
  have h2 : ⟪othersMean μ ℝ x hF.toLp, hG.toLp⟫_ℝ = ⟪hF.toLp, hG.toLp⟫_ℝ :=
    inner_condExpL2_eq_inner_fun (othersSigma_le x) _ _ (hGm.congr hG.coeFn_toLp.symm)
  have h3 := inner_othersMean_self μ ℝ x hF.toLp
  have h4 := sq_nonneg ‖othersMean μ ℝ x hF.toLp - hG.toLp‖
  rw [h1, integral_condVar_eq x hF]
  rw [← real_inner_self_eq_norm_sq] at h4 ⊢
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right] at h4 ⊢
  rw [real_inner_comm (othersMean μ ℝ x hF.toLp) hG.toLp, h2, h3] at h4
  rw [real_inner_comm hF.toLp hG.toLp, h3, real_inner_comm hF.toLp (othersMean μ ℝ x hF.toLp)]
  linarith only [h4]

end Phi44Eps.Proofs.HeatBathForm
