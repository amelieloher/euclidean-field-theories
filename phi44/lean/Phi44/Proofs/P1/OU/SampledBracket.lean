module

public import Phi44.Proofs.P1.OU.FoldedGradientEnergy
public import Phi44.Defs.S12.Response
import Phi44.Proofs.P1.OU.AnnularGrid
import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Phi44.Proofs.P1.OU.RealBracketComparison

/-!
# Sampled coefficients and gradients for the real bracket

These are the rescaled gradient and zero-mode comparison from paper
lines 4965–4973, with sums over all torus momenta.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- The coefficient of a sampled test on a single torus spin wave. -/
@[expose] public noncomputable def ouSampledCoeff (h : SchwartzTestFn) (R : ℝ)
    (j : TorusSite L) : ℂ :=
  (((L : ℂ) ^ 2)⁻¹ * (R : ℂ)) * ouAngularFourier h (R • torusMomentumBZ j)

/-- The scaled weak gradient of the sampled slow observable. -/
@[expose] public noncomputable def ouScaledSlowGrad
    (μ : Measure (TorusField L)) (c : TorusSite L → ℂ) (R : ℝ)
    (Z : TorusSite L → TorusField L → ℂ) (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (φ : TorusField L) (x : TorusSite L) : ℂ :=
  (R : ℂ) * ∑ j, c j * (G j φ x / (responseCoeff μ (wave j) (Z j) : ℂ))

/-- The folded zero-mode comparison gradient. -/
@[expose] public noncomputable def ouFoldedCorrectorGrad (h : SchwartzTestFn) (R : ℝ)
    (v : TorusField L → ℂ) (φ : TorusField L) (x : TorusSite L) : ℂ :=
  ouFold (toTorusSite L)
    (fun z : Site => ((R⁻¹ ^ 2 * h (R⁻¹ • WithLp.toLp 2 (fun k => (z k : ℝ))) : ℝ) : ℂ)) x *
    torusShift L x v φ

/-- All sampled modes with nonzero coefficient meet the energy cutoff
for the slow radius. -/
public theorem ou_sampled_coeff_cutoff (h : SchwartzTestFn) {a R : ℝ}
    (hR : 0 < R)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ a⁻¹)
    {j : TorusSite L} (hj : ouSampledCoeff h R j ≠ 0) :
    torusMomentumBZ j ∈ brillouinZone ∧ latticeSymbol (torusMomentumBZ j) ≤ ((a * R) ^ 2)⁻¹ := by
  have hp := hSupport _ (right_ne_zero_of_mul hj)
  rw [covariance_euclidNorm_smul, abs_of_pos hR] at hp
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  constructor
  · have hk (k : Fin 4) : -Real.pi ≤ torusMomentumBZ j k ∧ torusMomentumBZ j k ≤ Real.pi := by
      have hh := (j k).valMinAbs_mem_Ioc
      have h₁ : -(L : ℝ) ≤ ((j k).valMinAbs : ℝ) * 2 := by exact_mod_cast hh.1.le
      have h₂ : ((j k).valMinAbs : ℝ) * 2 ≤ (L : ℝ) := by exact_mod_cast hh.2
      exact ⟨(le_div_iff₀ hL).mpr (by nlinarith only [mul_le_mul_of_nonneg_right h₁ Real.pi_pos.le]),
        (div_le_iff₀ hL).mpr (by nlinarith only [mul_le_mul_of_nonneg_right h₂ Real.pi_pos.le])⟩
    exact ⟨fun k => (hk k).1, fun k => (hk k).2⟩
  · have hh : euclidNorm (torusMomentumBZ j) ≤ (a * R)⁻¹ := by
      rw [mul_inv, ← div_eq_mul_inv]
      exact (le_div_iff₀ hR).mpr (by simpa only [mul_comm] using hp)
    rw [← inv_pow]
    exact (ou_latticeSymbol_le_euclid_sq _).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2)

/-- The sampled slow gradient has square-integrable components. -/
public theorem ou_scaled_slow_grad_memLp (μ : Measure (TorusField L))
    (c : TorusSite L → ℂ) (R : ℝ)
    (Z : TorusSite L → TorusField L → ℂ) (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hG : ∀ j x, MemLp (fun φ => G j φ x) 2 μ) (x : TorusSite L) :
    MemLp (fun φ => ouScaledSlowGrad μ c R Z G φ x) 2 μ := by
  unfold ouScaledSlowGrad
  apply MemLp.const_mul
  refine memLp_finsetSum _ fun j _ => ?_
  simpa only [div_eq_mul_inv] using ((hG j x).mul_const _).const_mul (c j)

omit [NeZero L] in
/-- The folded corrector gradient has square-integrable components. -/
public theorem ou_folded_corrector_grad_memLp {μ : Measure (TorusField L)}
    (h : SchwartzTestFn) (R : ℝ) (v : TorusField L → ℂ) (hv : MemLp v 2 μ)
    (x : TorusSite L) (hx : MeasurePreserving (fun (φ : TorusField L) y => φ (y + x)) μ μ) :
    MemLp (fun φ => ouFoldedCorrectorGrad h R v φ x) 2 μ :=
  (hv.comp_measurePreserving hx).const_mul _

/-- Real folded weights commute with removing the real component of the
corrector. -/
public theorem ou_folded_corrector_remove_real (h : SchwartzTestFn) (R : ℝ)
    (v : TorusField L → ℂ) (φ : TorusField L) (x : TorusSite L) :
    ouFoldedCorrectorGrad h R v φ x - ((ouFoldedCorrectorGrad h R v φ x).re : ℂ) =
      ouFoldedCorrectorGrad h R (fun ψ => v ψ - ((v ψ).re : ℂ)) φ x := by
  unfold ouFoldedCorrectorGrad
  rw [ou_folded_real_weight, Complex.re_ofReal_mul, Complex.ofReal_mul, ← mul_sub]
  rfl

end Phi44.Proofs
