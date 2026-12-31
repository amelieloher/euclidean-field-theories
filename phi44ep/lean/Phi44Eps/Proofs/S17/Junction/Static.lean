module

public import Phi44Eps.Defs.S17.Definitions
public import Mathlib.Probability.Moments.Covariance
import Phi44Eps.Proofs.S16.Cost.Forms
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Order.Rate
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Lower.Terms

/-!
# The terms of the upper junction that are not a remainder

Paper `paper/phi44eps.tex`, lines 7385–7402. The derivative `∂E_{R,h}[ψ]`, tested with `a = K_R^{1/2}u`, is the covariance of `⟨a,φ⟩` with `ψ` and the mean of `θ⁻¹⟨a,∇ψ⟩` (`pairing_split`). The second term is bounded by
`gradient_term_sq_le`, the covariance of `Y_b` with `ψ` by `fast_term_sq_le`. The variances of the linear functions are bounded with `θ⁻¹` and `χ_R`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Junction

variable {M : ObsModel}

private theorem sqNorm_eq (a : M.Fld) : a ⬝ᵥ a = sqNorm a := by simp only [sqNorm, dotProduct, pow_two]

/-- `var(X_b) ≤ (θ⁻¹ + χ_R)|b|²`. -/
theorem variance_obs_le (hM : M.IsAdmissible) {R : ℝ} (hR : M.s₀ < R) (h b : M.Fld) : Var[M.obs b; M.etaLaw (.ofReal R) h] ≤ (M.θ⁻¹ + M.chi (.ofReal R)) * sqNorm b := by
  have hb := MeanDeriv.isBase_ofReal hM hR h
  have hR0 := hM.s₀_pos.trans hR
  have hθ := ObsForm.θ_pos hM
  have h1 := ObsForm.mobility_form_le hM hb b
  have h2 := ObsForm.sqNorm_mobility_le hM hb b
  have h3 := CostBounds.covAt_form_le hM hR0 h (M.mobility (.ofReal R) *ᵥ b)
  have h4 := SmoothGrad.chi_nonneg hM hR0
  rw [SmoothGrad.variance_obs hM hb, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ObsForm.mobility_symm hM hb b (M.covAt (.ofReal R) h *ᵥ (M.mobility (.ofReal R) *ᵥ b)),
    dotProduct_comm (M.covAt (.ofReal R) h *ᵥ (M.mobility (.ofReal R) *ᵥ b)), add_mul]
  rw [sqNorm_eq] at h1 h3
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hθ).le) (h3.trans (mul_le_mul_of_nonneg_left (h2.trans h1) h4))

theorem memLp_linear (hM : M.IsAdmissible) (R : ℝ≥0∞) (h a : M.Fld) : MemLp (fun p : M.Fld × M.Fld => a ⬝ᵥ p.1) 2 (M.fieldEtaLaw R h) :=
  memLp_finsetSum _ fun x _ => (MeanDeriv.memLp_fst hM R h x).const_mul (a x)

/-- `var(⟨a,φ⟩) ≤ χ_R |a|²`. -/
theorem variance_linear_le (hM : M.IsAdmissible) {R : ℝ} (hR : 0 < R) (h a : M.Fld) : Var[fun p => a ⬝ᵥ p.1; M.fieldEtaLaw (.ofReal R) h] ≤ M.chi (.ofReal R) * sqNorm a := by
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw hM (.ofReal R) h
  have h0 (x : TorusSite M.N) : MemLp (fun φ : M.Fld => φ x) 2 (M.spinLaw (.ofReal R) h) := by
    rw [← MeanDeriv.map_fst_fieldEtaLaw hM]
    exact (memLp_map_measure_iff (continuous_apply x).aestronglyMeasurable measurable_fst.aemeasurable).2 (MeanDeriv.memLp_fst hM _ h x)
  have e : Var[fun p => a ⬝ᵥ p.1; M.fieldEtaLaw (.ofReal R) h] = Var[fun φ : M.Fld => a ⬝ᵥ φ; M.spinLaw (.ofReal R) h] := by
    rw [← MeanDeriv.map_fst_fieldEtaLaw hM]
    exact (variance_map (μ := M.fieldEtaLaw (.ofReal R) h) (Y := Prod.fst) (X := fun φ : M.Fld => a ⬝ᵥ φ) (by fun_prop) measurable_fst.aemeasurable).symm
  have e2 : Var[fun φ : M.Fld => a ⬝ᵥ φ; M.spinLaw (.ofReal R) h] = a ⬝ᵥ (M.covAt (.ofReal R) h *ᵥ a) := by
    have h1 (x : TorusSite M.N) : MemLp (fun φ : M.Fld => a x * φ x) 2 (M.spinLaw (.ofReal R) h) := (h0 x).const_mul _
    rw [← covariance_self (X := fun φ : M.Fld => a ⬝ᵥ φ) (memLp_finsetSum _ fun x _ => h1 x).aestronglyMeasurable.aemeasurable]
    change cov[fun φ : M.Fld => ∑ x, a x * φ x, fun φ : M.Fld => ∑ x, a x * φ x; M.spinLaw (.ofReal R) h] = _
    rw [covariance_fun_sum_fun_sum h1 h1]
    simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    change _ = a x * (cov[fun φ : M.Fld => φ x, fun φ : M.Fld => φ y; M.spinLaw (.ofReal R) h] * a y)
    ring
  rw [e, e2, ← sqNorm_eq]
  exact CostBounds.covAt_form_le hM hR h a

/-- **e.obs.deriv, tested with a vector** (line 7387). -/
theorem pairing_split (hM : M.IsAdmissible) {R : ℝ} (hR : M.s₀ < R) (h a : M.Fld) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (hψ : M.HasGradient (.ofReal R) h ψ V)
    (hV : ∀ x, Integrable (fun η => V η x) (M.etaLaw (.ofReal R) h)) :
    a ⬝ᵥ M.meanGrad (.ofReal R) ψ h = cov[fun p => a ⬝ᵥ p.1, fun p => ψ p.2; M.fieldEtaLaw (.ofReal R) h] + M.θ⁻¹ * ∫ η, a ⬝ᵥ V η ∂M.etaLaw (.ofReal R) h := by
  have hb := MeanDeriv.isBase_ofReal hM hR h
  have hP := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal R) h
  have h1 := CostDual.memLp_of_hasGradient hM hb hψ
  have h2 := MeanDeriv.memLp_comp_snd h1
  have h3 := ((meanDerivative M hM R h hR).2.1 ψ h1).2.2.2 V hψ
  simp only [dotProduct]
  rw [covariance_fun_sum_left (fun x => (MeanDeriv.memLp_fst hM _ h x).const_mul (a x)) h2, integral_finsetSum _ fun x _ => (hV x).const_mul (a x), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h3 x, covariance_const_mul_left, integral_const_mul]
  ring

/-- The gradient of a function of the form domain is integrable. -/
theorem integrable_gradient (hM : M.IsAdmissible) {R : ℝ} (hR : M.s₀ < R) (h : M.Fld) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (hψ : M.HasGradient (.ofReal R) h ψ V) (x : TorusSite M.N) :
    Integrable (fun η => V η x) (M.etaLaw (.ofReal R) h) := by
  have hb := MeanDeriv.isBase_ofReal hM hR h
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) h
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (ObsForm.mobility_posDef hM hb).isUnit
  have h1 := ObsForm.slow_hasGradient hM hb one_pos (0 : M.Fld)
  have h2 := (slowPartForm M hM _ h hb 1 one_pos ((M.mobility (.ofReal R))⁻¹ *ᵥ Pi.single x 1)).2.1
  have h3 := (gradientUnique M hM _ h hb _ _ _ _ hψ h2).2.2.1
  refine h3.congr (.of_forall fun η => ?_)
  simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, dotProduct_single_one]

/-- **The second term in line 7387**: `(θ⁻¹ E[⟨K_R^{1/2}u, ∇ψ⟩])² ≤ θ⁻¹(2θ⁻¹ + χ_R)|u|² 𝒟(ψ)`, for `u ≥ 0`. -/
theorem gradient_term_sq_le (hM : M.IsAdmissible) {R : ℝ} (hR : 2 * M.s₀ ≤ R) (h : M.Fld) {u : M.Fld} (hu : 0 ≤ u) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (hψ : M.HasGradient (.ofReal R) h ψ V) :
    (M.θ⁻¹ * ∫ η, (M.smooth R *ᵥ u) ⬝ᵥ V η ∂M.etaLaw (.ofReal R) h) ^ 2 ≤ M.θ⁻¹ * (2 * M.θ⁻¹ + M.chi (.ofReal R)) * sqNorm u * M.energy (.ofReal R) h V V := by
  have h0 := hM.s₀_pos
  have hR1 : M.s₀ < R := by linarith
  have hb := MeanDeriv.isBase_ofReal hM hR1 h
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) h
  have hθ := ObsForm.θ_pos hM
  have hu' := (Matrix.isUnit_iff_isUnit_det _).1 (ObsForm.mobility_posDef hM hb).isUnit
  set a := M.smooth R *ᵥ u with ha
  have ha0 : 0 ≤ a := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M R x y) (hu y)
  set w := (M.mobility (.ofReal R))⁻¹ *ᵥ a with hw
  have e0 : M.mobility (.ofReal R) *ᵥ w = a := by rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu', Matrix.one_mulVec]
  have h2 := (slowPartForm M hM _ h hb 1 one_pos w).2.1
  have e1 : ∫ η, a ⬝ᵥ V η ∂M.etaLaw (.ofReal R) h = M.energy (.ofReal R) h (fun _ => w) V := by
    refine integral_congr_ae (.of_forall fun η => ?_)
    simp only
    rw [ObsForm.mobility_symm hM hb, e0, dotProduct_comm]
  have e2 : M.energy (.ofReal R) h (fun _ => w) (fun _ => w) = w ⬝ᵥ a := by
    simp only [ObsModel.energy, e0, integral_const, probReal_univ, one_smul]
  have h3 := Lower.abs_energy_le hM hb h2 hψ
  have hw0 := CostDual.energy_nonneg hM hb (fun _ => w)
  have hV0 := CostDual.energy_nonneg hM hb V
  have h4 : M.energy (.ofReal R) h (fun _ => w) V ^ 2 ≤ w ⬝ᵥ a * M.energy (.ofReal R) h V V := by
    rw [← sq_abs, ← e2]
    refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hw0, Real.sq_sqrt hV0]
  have h5 := SmoothGrad.form_smooth_le hM hR h u
  rw [← ha, Matrix.add_mulVec, dotProduct_add, sqNorm_eq] at h5
  have h6 : 0 ≤ a ⬝ᵥ (M.covAt (.ofReal R) h *ᵥ a) :=
    dotProduct_nonneg_of_nonneg ha0 fun x => Finset.sum_nonneg fun y _ => mul_nonneg (SmoothGrad.covAt_bounds hM (h0.trans hR1) h x y).1 (ha0 y)
  have h7 : a ⬝ᵥ ((M.θ • M.mobility (.ofReal R))⁻¹ *ᵥ a) = M.θ⁻¹ * (w ⬝ᵥ a) := by
    have h8 := ObsLaws.inv_smul_smul hu' (inv_ne_zero hθ.ne')
    rw [inv_inv] at h8
    rw [h8, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  rw [h7] at h5
  have h9 := inv_pos.2 hθ
  rw [e1, mul_pow]
  calc M.θ⁻¹ ^ 2 * M.energy (.ofReal R) h (fun _ => w) V ^ 2 ≤ M.θ⁻¹ ^ 2 * (w ⬝ᵥ a * M.energy (.ofReal R) h V V) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = M.θ⁻¹ * (M.θ⁻¹ * (w ⬝ᵥ a)) * M.energy (.ofReal R) h V V := by ring
    _ ≤ M.θ⁻¹ * ((2 * M.θ⁻¹ + M.chi (.ofReal R)) * sqNorm u) * M.energy (.ofReal R) h V V := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h9.le) hV0
    _ = _ := by ring

/-- **The first part** (line 7400): `E[Y_b ψ]² ≤ κ⁻¹ Γ_κ[b] 𝒟(ψ)`, and `E[Y_b²] ≤ Γ_κ[b] ≤ var(X_b)`. -/
theorem fast_term_sq_le (hM : M.IsAdmissible) {R : ℝ} (hR : M.s₀ < R) (h b : M.Fld) {κ : ℝ} (hκ : 0 < κ) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (hψ : M.HasGradient (.ofReal R) h ψ V) :
    cov[M.fast (.ofReal R) h κ b, ψ; M.etaLaw (.ofReal R) h] ^ 2 ≤ κ⁻¹ * Var[M.obs b; M.etaLaw (.ofReal R) h] * M.energy (.ofReal R) h V V ∧
      Var[M.fast (.ofReal R) h κ b; M.etaLaw (.ofReal R) h] ≤ Var[M.obs b; M.etaLaw (.ofReal R) h] := by
  have hb := MeanDeriv.isBase_ofReal hM hR h
  obtain ⟨s1, -, s3, -, s5, -, -, -, s9⟩ := slowPartForm M hM _ h hb κ hκ b
  have r := ((responseRate M hM _ h hb b).1 κ hκ).2.2.2.2.2
  have hψ2 := CostDual.memLp_of_hasGradient hM hb hψ
  have hV0 := CostDual.energy_nonneg hM hb V
  have hU0 := CostDual.energy_nonneg hM hb (M.slowGrad (.ofReal R) h κ b)
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) h
  constructor
  · rw [ObsResponse.covariance_fast hM hb hκ b hψ2]
    have h1 := Lower.abs_energy_le hM hb s1 hψ
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hU0, Real.sq_sqrt hV0, s3 ψ V hψ, mul_pow] at h2
    have h3 : κ ^ 2 * (∫ η, M.fast (.ofReal R) h κ b η * ψ η ∂M.etaLaw (.ofReal R) h) ^ 2 ≤ κ ^ 2 * (κ⁻¹ * Var[M.obs b; M.etaLaw (.ofReal R) h] * M.energy (.ofReal R) h V V) := by
      refine h2.trans ((mul_le_mul_of_nonneg_right (s9.trans (mul_le_mul_of_nonneg_left r hκ.le)) hV0).trans_eq ?_)
      field_simp
    exact le_of_mul_le_mul_left h3 (by positivity)
  · have h1 := variance_le_expectation_sq (ObsResponse.memLp_fast hM hb κ b).aestronglyMeasurable
    have h2 := mul_nonneg (inv_pos.2 hκ).le hU0
    refine h1.trans ?_
    simp only [Pi.pow_apply]
    linarith

end Phi44Eps.Proofs.Junction
