module

public import Phi44Eps.Defs.S16.Response
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Moments of the flux

Paper `paper/phi44eps.tex`, lines 6605–6616. The bound `J_b(x)² ≤ Σ_R(0) |∇U_b|_Σ²` (Cauchy and Schwarz for the form of `Σ_R`), the fourth moment as an integral, the interpolation
`E[f²] ≤ t E[f] + t⁻² E[f⁴]` for `f ≥ 0`, and `θ R^α ≤ C (R/s₀)²` for `R ≥ s₀`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FluxBounds

open ObsForm

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- `(Σ_R v)(x)² ≤ Σ_R(0) ⟨v, Σ_R v⟩` (line 6605). -/
theorem abs_mobility_mulVec_le (hM : M.IsAdmissible) (hb : M.IsBase R h) (v : M.Fld) (x : TorusSite M.N) :
    |(M.mobility R *ᵥ v) x| ≤ √(M.mobility R 0 0) * √(v ⬝ᵥ (M.mobility R *ᵥ v)) := by
  have hS := (mobility_posDef hM hb).posSemidef
  have h1 (t : ℝ) : 0 ≤ M.mobility R 0 0 * (t * t) + (2 * (M.mobility R *ᵥ v) x) * t + v ⬝ᵥ (M.mobility R *ᵥ v) := by
    have h2 : 0 ≤ (v + t • Pi.single x 1) ⬝ᵥ (M.mobility R *ᵥ (v + t • Pi.single x 1)) := by
      have h3 := hS.dotProduct_mulVec_nonneg (v + t • Pi.single x 1)
      rwa [star_trivial] at h3
    have h3 : v ⬝ᵥ (M.mobility R *ᵥ Pi.single x 1) = (M.mobility R *ᵥ v) x := by rw [mobility_symm hM hb, single_one_dotProduct]
    have h4 : Pi.single x 1 ⬝ᵥ (M.mobility R *ᵥ Pi.single x 1) = M.mobility R 0 0 := by
      rw [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, MobilityBounds.isConv_mobility M R x x, sub_self]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, h3, h4,
      single_one_dotProduct] at h2
    simp only [smul_eq_mul] at h2
    linarith only [h2]
  have h5 := discrim_le_zero h1
  have h6 : 0 ≤ v ⬝ᵥ (M.mobility R *ᵥ v) := by
    have h7 := hS.dotProduct_mulVec_nonneg v
    rwa [star_trivial] at h7
  have h7 : 0 ≤ M.mobility R 0 0 := hS.diag_nonneg
  rw [← Real.sqrt_mul h7]
  refine Real.abs_le_sqrt ?_
  rw [discrim] at h5
  linarith only [h5]

/-- A bound of the norm in `L⁴` bounds the integral of the fourth power. -/
theorem integral_pow_four_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : MemLp f 4 μ) (h : eLpNorm f 4 μ ≤ .ofReal A) :
    Integrable (fun x => f x ^ 4) μ ∧ ∫ x, f x ^ 4 ∂μ ≤ A ^ 4 := by
  have e (x : X) : ‖f x‖ ^ (4 : ℝ≥0∞).toReal = f x ^ 4 := by
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) _
  have h1 := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have h2 := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  simp only [e] at h1 h2
  have h0 : 0 ≤ ∫ x, f x ^ 4 ∂μ := integral_nonneg fun x => by positivity
  refine ⟨h1, ?_⟩
  rw [h2, ENNReal.ofReal_le_ofReal_iff hA, ENNReal.toReal_ofNat] at h
  have h3 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h 4
  rwa [← Real.rpow_natCast (_ ^ _) 4, ← Real.rpow_mul h0, show (4 : ℝ)⁻¹ * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h3

/-- **Interpolation**: `E[f²] ≤ t E[f] + t⁻² E[f⁴]` for `f ≥ 0` and `t > 0`. -/
theorem integral_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (h0 : ∀ᵐ x ∂μ, 0 ≤ f x) (h1 : Integrable f μ) (h2 : Integrable (fun x => f x ^ 2) μ)
    (h4 : Integrable (fun x => f x ^ 4) μ) {t : ℝ} (ht : 0 < t) : ∫ x, f x ^ 2 ∂μ ≤ t * ∫ x, f x ∂μ + (t ^ 2)⁻¹ * ∫ x, f x ^ 4 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _) (h4.const_mul _)]
  refine integral_mono_ae h2 ((h1.const_mul _).add (h4.const_mul _)) (h0.mono fun x hx => ?_)
  change f x ^ 2 ≤ t * f x + (t ^ 2)⁻¹ * f x ^ 4
  rcases le_total (f x) t with h | h
  · have h5 : 0 ≤ (t ^ 2)⁻¹ * f x ^ 4 := by positivity
    nlinarith only [h5, h, hx]
  · have h5 : f x ^ 2 ≤ (t ^ 2)⁻¹ * f x ^ 4 := by
      rw [le_inv_mul_iff₀ (by positivity)]
      calc t ^ 2 * f x ^ 2 ≤ f x ^ 2 * f x ^ 2 := by gcongr
        _ = _ := by ring
    have h6 := mul_nonneg ht.le hx
    linarith only [h5, h6]

/-- `θ R^α ≤ C (R/s₀)²` for `R ≥ s₀`. -/
theorem exists_θ_mul_rpow_le : ∃ C : ℝ, 0 < C ∧ ∀ M : ObsModel, M.IsAdmissible → ∀ R : ℝ, M.s₀ ≤ R → M.θ * R ^ M.α ≤ C * (R / M.s₀) ^ 2 := by
  obtain ⟨m, hm, C, hC, h⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨m⁻¹, inv_pos.2 hm, fun M hM R hR => ?_⟩
  have h0 := hM.s₀_pos
  have h1 := (h (1 - alphaExp M.ε / 2) ⟨by unfold alphaExp; linarith [hM.ε_le], by unfold alphaExp; linarith [hM.ε_nonneg]⟩).1
  have hα : M.α ≤ 2 := by unfold ObsModel.α alphaExp; linarith [hM.ε_le]
  have e : M.θ * R ^ M.α = (Real.Gamma (1 - alphaExp M.ε / 2))⁻¹ * (R / M.s₀) ^ M.α := by
    change M.s₀ ^ (-M.α) / Real.Gamma (1 - alphaExp M.ε / 2) * R ^ M.α = _
    rw [Real.rpow_neg h0.le, Real.div_rpow (h0.le.trans hR) h0.le]
    ring
  rw [e, ← Real.rpow_natCast]
  exact mul_le_mul (inv_anti₀ hm h1) (Real.rpow_le_rpow_of_exponent_le ((one_le_div h0).2 hR) (by simpa using hα)) (Real.rpow_nonneg (div_nonneg (h0.le.trans hR) h0.le) _)
    (inv_pos.2 hm).le

end Phi44Eps.Proofs.FluxBounds
