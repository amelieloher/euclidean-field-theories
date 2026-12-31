module

public import Phi44.Proofs.P1.OU.SamplingInversion
public import Phi44.Proofs.P1.OU.SamplingFourier
import Phi44.Proofs.S8b.Coef.LatticeSums

/-!
# The annular Schwartz test on the tuned torus

The weights in line 4948 are summable. Once the rescaled Fourier support
is inside the Brillouin zone, Poisson summation gives the coefficients
in line 4950, with the torus momentum represented in that zone.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

/-- The weights of the sampled Schwartz test in paper line 4948. -/
@[expose] public noncomputable def ouSampleWeight (h : SchwartzTestFn) (R : ℝ) (x : Site) : ℝ :=
  R⁻¹ ^ 3 * h (R⁻¹ • WithLp.toLp 2 (fun k => (x k : ℝ)))

private theorem ou_euclid_norm_coordinate (p : Fin 4 → ℝ) (i : Fin 4) :
    |p i| ≤ euclidNorm p := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (p k))]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (p k)) (Finset.mem_univ _)

/-- The absolute lattice samples are summable at each strictly positive
scale. The sixth Schwartz seminorm controls the nonzero sites. -/
public theorem ou_sample_weight_summable (h : SchwartzTestFn) {R : ℝ} (hR : 0 < R) :
    Summable (fun z => |ouSampleWeight h R z|) := by
  let B := SchwartzMap.seminorm ℝ 6 0 h
  have hB (y : Space) : ‖y‖ ^ 6 * |h y| ≤ B := by
    simpa only [B, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.le_seminorm ℝ 6 0 y
  refine (coef_lattice_inv_six_summable.mul_left (R ^ 3 * B)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne (0 : Site)] with z hz
  let y : Space := R⁻¹ • WithLp.toLp 2 (fun k => (z k : ℝ))
  have hzpos : 0 < siteNorm z := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
    have hcast : (z k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hh := ou_euclid_norm_coordinate (fun k => (z k : ℝ)) k
    exact (abs_pos.mpr hcast).trans_le hh
  have hnorm : ‖y‖ = R⁻¹ * siteNorm z := by
    rw [show y = R⁻¹ • (WithLp.toLp 2 (fun k => (z k : ℝ)) : Space) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), EuclideanSpace.norm_eq]
    simp only [siteNorm, Real.norm_eq_abs, sq_abs]
  have hineq := hB y
  rw [hnorm, mul_pow, inv_pow] at hineq
  have hstep : |h y| ≤ R ^ 6 * B / siteNorm z ^ 6 := by
    apply (le_div_iff₀ (pow_pos hzpos _)).mpr
    have hh := mul_le_mul_of_nonneg_left hineq (pow_nonneg hR.le 6)
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul, mul_comm (siteNorm z ^ 6)] at hh
    exact hh
  rw [Real.norm_eq_abs, abs_abs, ouSampleWeight, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ R⁻¹ ^ 3 * (R ^ 6 * B / siteNorm z ^ 6) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = _ := by
      field_simp [hR.ne', hzpos.ne']

/-- The actual periodized Schwartz test is the Fourier sum used for
the slow observable at paper line 4950. -/
public theorem ou_sampled_torus_test (hPoisson : TorusPoissonSummation.Stmt) (h : SchwartzTestFn)
    {R b : ℝ} (hR : 0 < R) (hband : b < Real.pi * R)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ b)
    {L : ℕ} [NeZero L] (φ : TorusField L) :
    (∑' z : Site, (ouSampleWeight h R z : ℂ) * (periodize L φ z : ℂ)) =
      ∑ j : TorusSite L, (((L : ℂ) ^ 2)⁻¹ * (R : ℂ) *
        ouAngularFourier h (R • torusMomentumBZ j)) * wave j φ := by
  let H := fun q : Fin 4 → ℝ => (R : ℂ) * ouAngularFourier h (R • q)
  have hc : Continuous H :=
    ((ou_angularFourier_continuous h).comp (continuous_id.const_smul R)).const_mul _
  have hs (q : Fin 4 → ℝ) (hq : H q ≠ 0) (k : Fin 4) : |q k| < Real.pi := by
    have hB := hSupport (R • q) (right_ne_zero_of_mul hq)
    have hK := (ou_euclid_norm_coordinate (R • q) k).trans hB
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR] at hK
    exact lt_of_mul_lt_mul_left ((hK.trans_lt hband).trans_eq (mul_comm Real.pi R)) hR.le
  have ha : Summable (fun z => ‖(ouSampleWeight h R z : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ou_sample_weight_summable h hR
  have hh := ou_sampled_fourier_torus_test hPoisson hc hs _ ha
    (fun z => (ou_inverse_scaled_symbol h hR z).symm) φ
  simpa only [H, mul_assoc] using hh

end Phi44.Proofs
