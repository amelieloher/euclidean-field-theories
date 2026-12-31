module

public import Phi44Eps.Statements.Foundations.FndB.HeatBathIsing
import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
import Phi44Eps.Proofs.Foundations.HeatBathForm.Abstract
import Phi44Eps.Proofs.Foundations.HeatBathForm.Resolvent
import Phi44Eps.Proofs.Foundations.HeatBathForm.Spectral
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# The spectral measure of the response

`HeatBathSpectrum.Stmt` (paper `paper/phi44eps.tex`, lines 9407–9410). The spectral theorem is used on the complex space `L²(μ; ℂ)`: the inclusion of the real functions preserves the inner product and
commutes with the conditional means. For the Ising law `∑_{y≠x} v(y)φ(y)` is a competitor in the conditional variance at `x`, and `(v(x)φ(x))² = b v(x)²`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal Matrix

namespace Phi44Eps.Proofs

open HeatBathForm

/-- The inclusion of the real functions into the complex ones. -/
private noncomputable def toComplex {X : Type*} (μ : Measure (X → ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ

private theorem coeFn_toComplex {X : Type*} {μ : Measure (X → ℝ)} (f : Lp ℝ 2 μ) : toComplex μ f =ᵐ[μ] fun φ => (f φ : ℂ) := Complex.ofRealCLM.coeFn_compLp f

private theorem re_inner_toComplex {X : Type*} {μ : Measure (X → ℝ)} (f g : Lp ℝ 2 μ) : (⟪toComplex μ f, toComplex μ g⟫_ℂ).re = ⟪f, g⟫_ℝ := by
  have h : ⟪toComplex μ f, toComplex μ g⟫_ℂ = ((⟪f, g⟫_ℝ : ℝ) : ℂ) := by
    rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toComplex f, coeFn_toComplex g] with φ h1 h2
    rw [h1, h2]
    simp
  rw [h, Complex.ofReal_re]

private theorem energyOp_toComplex {X : Type*} [Fintype X] {μ : Measure (X → ℝ)} (f : Lp ℝ 2 μ) : energyOp μ ℂ (toComplex μ f) = toComplex μ (energyOp μ ℝ f) := by
  rw [energyOp_apply, energyOp_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sub]
  congr 1
  exact Lp.ext (condExpL2_comp_continuousLinearMap ℝ ℂ (othersSigma_le x) Complex.ofRealCLM f)

private theorem exists_response_measure {X : Type*} [Fintype X] (μ : Measure (X → ℝ)) [IsProbabilityMeasure μ] {f : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) :
    ∃ ϱ : Measure ℝ, IsFiniteMeasure ϱ ∧ ϱ (Iio 0) = 0 ∧ ϱ.real univ = heatBathForm μ f ∧ ∀ κ : ℝ, 0 < κ → heatBathResponse μ κ f = ∫ x, (κ + x)⁻¹ ∂ϱ := by
  obtain ⟨ϱ, h1, h2, h3, h4⟩ := exists_weighted_spectral_measure (energyOp_isPositive μ ℂ) (toComplex μ hf.toLp)
  refine ⟨ϱ, h1, h2, ?_, fun κ hκ => ?_⟩
  · rw [h3, energyOp_toComplex, re_inner_toComplex, heatBathForm_eq_inner hf]
  · obtain ⟨F, hF⟩ := exists_resolvent (energyOp_isPositive μ ℝ) hκ hf.toLp
    rw [heatBathResponse_eq hκ hf hF, ← h4 κ hκ (toComplex μ F) (by rw [energyOp_toComplex, ← map_smul, ← map_add, hF]), ← map_sub, re_inner_toComplex]

/-- The form of a linear function under the Ising law. -/
private theorem heatBathForm_linear_le {X : Type*} [Fintype X] [DecidableEq X] {b : ℝ} (J : Matrix X X ℝ) (h v : X → ℝ) (hb : 0 < b) :
    heatBathForm (ferroLaw ⊤ b J h) (fun φ => v ⬝ᵥ φ) ≤ b * ∑ x, v x ^ 2 := by
  have := Signs.isProbabilityMeasure_ferroLaw_top b J h
  rw [heatBathForm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  let G : (X → ℝ) → ℝ := fun φ => ∑ y : {y // y ≠ x}, v y * φ y
  have hG : Measurable[othersSigma x] G :=
    (show Measurable fun ψ : {y // y ≠ x} → ℝ => ∑ y : {y // y ≠ x}, v y * ψ y by fun_prop).comp (comap_measurable fun (φ : X → ℝ) (y : {y // y ≠ x}) => φ y)
  have hF : Measurable fun φ : X → ℝ => v ⬝ᵥ φ := by
    simp only [dotProduct]
    fun_prop
  refine (integral_condVar_le x (HeatBath.memLp_law J h hb hF 2) (HeatBath.memLp_law J h hb (hG.mono (othersSigma_le x) le_rfl) 2) hG.stronglyMeasurable.aestronglyMeasurable).trans_eq ?_
  have hc : ∀ᵐ φ ∂ferroLaw ⊤ b J h, (v ⬝ᵥ φ - G φ) ^ 2 = b * v x ^ 2 := by
    refine (HeatBath.ae_law_iff J h hb).2 fun σ => ?_
    have h1 : v ⬝ᵥ spinField b σ = v x * spinField b σ x + G (spinField b σ) := Fintype.sum_eq_add_sum_subtype_ne (fun y => v y * spinField b σ y) x
    have h2 : spinField b σ x ^ 2 = b := by
      rw [HeatBath.spinField_apply, ← sq_abs, HeatBath.abs_spinValue, Real.sq_sqrt hb.le]
    rw [h1, add_sub_cancel_right, mul_pow, h2, mul_comm]
  rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]

/-- **The spectral measure of the response.** -/
public theorem heatBathSpectrum : HeatBathSpectrum.Stmt :=
  ⟨fun _ _ μ _ _ _ hf => exists_response_measure μ hf, fun _ _ _ _ J h v hb _ => heatBathForm_linear_le J h v hb⟩

end Phi44Eps.Proofs
