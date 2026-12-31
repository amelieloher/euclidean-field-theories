module

public import Phi44.Proofs.P1.OU.SampledTorus
import Phi44.Proofs.S9.Crit.MomentumGrid
import Phi44.Proofs.Foundations.Fnd.Riemann
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Norm of the sampled Fourier coefficients

The sum in paper line 4950 converges by a momentum Riemann sum at fixed
observation scale. An angular-frequency change of variables and
Schwartz Plancherel identify its limit.
-/

open Filter MeasureTheory Set Topology
open scoped FourierTransform

namespace Phi44.Proofs

private theorem ou_grid_representative_identity {L : ℕ} [NeZero L]
    (H : (Fin 4 → ℝ) → ℝ) (hH : ∀ q, H q ≠ 0 → ∀ k, |q k| < Real.pi) (j : TorusSite L) :
    H (criticalCenteredMomentum j) = H (torusMomentumBZ j) := by
  by_cases h : ∃ k, 2 * (j k).val = L
  · obtain ⟨k, hk⟩ := h
    have hNeg : -(j k) = j k := (ZMod.neg_eq_self_iff _).mpr (Or.inr hk)
    have hInt : (j k).valMinAbs * 2 = (L : ℤ) := (ZMod.valMinAbs_mul_two_eq_iff _).mpr hk
    have hCast : ((j k).valMinAbs : ℝ) * 2 = (L : ℝ) := by exact_mod_cast hInt
    have hdiv : ((j k).valMinAbs : ℝ) / L = 1 / 2 :=
      (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne L))).mpr (by linarith only [hCast])
    have h1 : torusMomentumBZ j k = Real.pi := by
      rw [torusMomentumBZ, mul_div_assoc, hdiv]
      ring
    have h2 : criticalCenteredMomentum j k = -Real.pi := by
      rw [criticalCenteredMomentum, criticalCenteredIndex, hNeg, Int.cast_neg, mul_div_assoc,
        neg_div, hdiv]
      ring
    have hz (q : Fin 4 → ℝ) (hq : |q k| = Real.pi) : H q = 0 := by
      by_contra hn
      exact (lt_irrefl Real.pi) (hq ▸ hH q hn k)
    rw [hz (torusMomentumBZ j) (by rw [h1, abs_of_nonneg Real.pi_pos.le]),
      hz (criticalCenteredMomentum j) (by rw [h2, abs_neg, abs_of_nonneg Real.pi_pos.le])]
  · congr 1
    funext k
    simp only [criticalCenteredMomentum, criticalCenteredIndex, torusMomentumBZ,
      ZMod.valMinAbs_neg_of_ne_half (fun hk => h ⟨k, hk⟩), neg_neg]

private theorem ou_euclid_coord_bound (q : Fin 4 → ℝ) (k : Fin 4) :
    |q k| ≤ euclidNorm q := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (q i))]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (q i)) (Finset.mem_univ _)

private theorem ou_scaled_fourier_sq_integral (h : SchwartzTestFn) {R : ℝ} (hR : 0 < R) :
    R ^ 4 * ((2 * Real.pi)⁻¹ ^ 4 * ∫ q, ‖ouAngularFourier h (R • q)‖ ^ 2) =
      ∫ x, h x ^ 2 := by
  let f := h.postcompCLM Complex.ofRealCLM
  let G := fun v : Space => ‖(𝓕 f) v‖ ^ 2
  let s := R / (2 * Real.pi)
  have hs : 0 < s := div_pos hR Real.two_pi_pos
  have he (q : Fin 4 → ℝ) : ‖ouAngularFourier h (R • q)‖ ^ 2 = G (s • WithLp.toLp 2 q) := by
    have harg : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 (R • q) : Space) = s • WithLp.toLp 2 q := by
      ext k
      change (2 * Real.pi)⁻¹ * (R * q k) = s * q k
      rw [show s = R * (2 * Real.pi)⁻¹ from div_eq_mul_inv ..]
      ring
    rw [ouAngularFourier, harg]
  have hchange : (∫ q : Fin 4 → ℝ, G (s • WithLp.toLp 2 q)) =
      s⁻¹ ^ 4 * ∫ v, G v := by
    rw [(PiLp.volume_preserving_toLp (Fin 4)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun v : Space => G (s • v))]
    rw [Measure.integral_comp_smul_of_nonneg volume G s (hR := hs.le), finrank_euclideanSpace_fin,
      inv_pow, smul_eq_mul]
  have hPl : ∫ v, G v = ∫ x, h x ^ 2 := by
    simpa only [G, f, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] using SchwartzMap.integral_norm_sq_fourier f
  simp_rw [he, hchange, hPl]
  dsimp only [s]
  field_simp [Real.pi_ne_zero, hR.ne']

/-- The rescaled squared coefficient sum in line 4950 tends to the
Schwartz test's squared L² norm as the torus side tends to infinity. -/
public theorem ou_sampled_coeff_norm_limit (h : SchwartzTestFn) {R b : ℝ} (hR : 0 < R)
    (hband : b < Real.pi * R)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ b)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) (hEven : ∀ n, Even (L n)) :
    Tendsto (fun n => R ^ 2 * ∑ j : TorusSite (L n),
      ‖(((L n : ℂ) ^ 2)⁻¹ * (R : ℂ)) * ouAngularFourier h (R • torusMomentumBZ j)‖ ^ 2)
      atTop (𝓝 (∫ x, h x ^ 2)) := by
  let H := fun q : Fin 4 → ℝ => ‖ouAngularFourier h (R • q)‖ ^ 2
  have hC : Continuous H :=
    (((ou_angularFourier_continuous h).comp (continuous_id.const_smul R)).norm.pow 2)
  have hs (q : Fin 4 → ℝ) (hq : H q ≠ 0) (k : Fin 4) : |q k| < Real.pi := by
    have hq' : ouAngularFourier h (R • q) ≠ 0 := by
      intro hzero
      exact hq (by simp [H, hzero])
    have hK := (ou_euclid_coord_bound (R • q) k).trans (hSupport (R • q) hq')
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR] at hK
    exact lt_of_mul_lt_mul_left ((hK.trans_lt hband).trans_eq (mul_comm Real.pi R)) hR.le
  have hI : (∫ q in brillouinZone, H q) = ∫ q, H q := by
    rw [← integral_indicator (show MeasurableSet brillouinZone from measurableSet_Icc)]
    apply integral_congr_ae
    refine Eventually.of_forall fun q => ?_
    by_cases hq : q ∈ brillouinZone
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq]
      by_contra hz
      have hh := hs q (Ne.symm hz)
      exact hq ⟨fun k => (abs_lt.mp (hh k)).1.le, fun k => (abs_lt.mp (hh k)).2.le⟩
  have hGrid := (critical_centeredGrid_limit riemannSumOfCellOscillation hC.continuousOn hL hEven).const_mul (R ^ 4)
  have hlim : R ^ 4 * ((2 * Real.pi)⁻¹ ^ 4 * ∫ q, H q) = ∫ x, h x ^ 2 :=
    ou_scaled_fourier_sq_integral h hR
  rw [hI, hlim] at hGrid
  refine hGrid.congr fun n => ?_
  simp_rw [H, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hR.le, mul_pow, ← inv_pow]
  simp_rw [show ∀ j : TorusSite (L n), ‖ouAngularFourier h (R • criticalCenteredMomentum j)‖ ^ 2 =
    ‖ouAngularFourier h (R • torusMomentumBZ j)‖ ^ 2 from ou_grid_representative_identity H hs]
  simp_rw [← Finset.mul_sum]
  ring

end Phi44.Proofs
