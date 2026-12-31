module

public import Phi44.Proofs.P1.OU.RealFourierProfile
public import Phi44.Proofs.P1.OU.BackwardHeatPieces
import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Phi44.Proofs.P1.OU.CompactSchwartzFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Schwartz realizations of the backward heat coefficients

An annular Schwartz test is evolved by multiplication of its Fourier
transform by the real even exponential. Each piece of the profile in
paper lines 4989–4992 is a real Schwartz test with the same support.
-/

open Filter MeasureTheory Set
open scoped FourierTransform ContDiff

namespace Phi44.Proofs

private theorem ou_euclid_norm_withLp (q : Fin 4 → ℝ) :
    ‖(WithLp.toLp 2 q : Space)‖ = euclidNorm q := by
  rw [EuclideanSpace.norm_eq]
  simp only [euclidNorm, Real.norm_eq_abs, sq_abs]

private theorem ou_angular_support_compact (h : SchwartzTestFn) (B : ℝ)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ B) :
    HasCompactSupport (⇑(𝓕 (h.postcompCLM Complex.ofRealCLM) : SchwartzMap Space ℂ)) := by
  apply (isCompact_closedBall (0 : Space) (B / (2 * Real.pi))).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  let q : Fin 4 → ℝ := (2 * Real.pi) • WithLp.ofLp p
  have he : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 q : Space) = p := by
    change (2 * Real.pi)⁻¹ • ((2 * Real.pi) • p) = p
    rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  have hq : ouAngularFourier h q ≠ 0 := by
    rw [ouAngularFourier, he]
    exact hp
  have hNorm := hSupport q hq
  rw [covariance_euclidNorm_smul, abs_of_pos Real.two_pi_pos, ← ou_euclid_norm_withLp,
    WithLp.toLp_ofLp] at hNorm
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀ Real.two_pi_pos).mpr (by simpa only [mul_comm] using hNorm)

private noncomputable def ou_heat_spectral_factor (u : ℝ) (p : Space) : ℝ :=
  Real.exp (-u * ((2 * Real.pi) ^ 2 * ‖p‖ ^ 2))

private theorem ou_heat_spectral_factor_smooth (u : ℝ) :
    ContDiff ℝ ∞ (ou_heat_spectral_factor u) := by
  unfold ou_heat_spectral_factor
  have hn : ContDiff ℝ ∞ (fun p : Space => ‖p‖ ^ 2) := contDiff_norm_sq ℝ
  have hC (c : ℝ) : ContDiff ℝ ∞ (fun _ : Space => c) := contDiff_const
  exact ((hC (-u)).mul ((hC ((2 * Real.pi) ^ 2)).mul hn)).exp

/-- Each heat-evolved annular profile has an actual real Schwartz
realization, with the angular-frequency convention of Theorem D. -/
public theorem ou_heat_schwartz_realization (h : SchwartzTestFn) (B u : ℝ)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ B) :
    ∃ v : SchwartzTestFn, ∀ q : Fin 4 → ℝ,
      ouAngularFourier v q = (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * ouAngularFourier h q := by
  let m := ou_heat_spectral_factor u
  let H : SchwartzMap Space ℂ := 𝓕 (h.postcompCLM Complex.ofRealCLM)
  let F : Space → ℂ := fun p => (m p : ℂ) * H p
  have hH : HasCompactSupport (H : Space → ℂ) := ou_angular_support_compact h B hSupport
  have hfc : HasCompactSupport F := by
    exact hH.mul_left (f := fun p : Space => (m p : ℂ))
  have hfs : ContDiff ℝ ∞ F :=
    ((Complex.ofRealCLM.contDiff).comp (ou_heat_spectral_factor_smooth u)).mul (H.smooth ⊤)
  let F' : SchwartzMap Space ℂ := hfc.toSchwartzMap hfs
  have hEven (p : Space) : m (-p) = m p := by simp [m, ou_heat_spectral_factor]
  obtain ⟨v, hv⟩ := ou_real_schwartz_spectral_profile h m hEven F' (fun _ => rfl)
  refine ⟨v, fun q => ?_⟩
  let p : Space := (2 * Real.pi)⁻¹ • WithLp.toLp 2 q
  change (𝓕 (v.postcompCLM Complex.ofRealCLM)) p =
    (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * H p
  rw [hv]
  change (m p : ℂ) * H p = _
  congr 2
  simp only [m, ou_heat_spectral_factor, p, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos,
    ou_euclid_norm_withLp, mul_pow, inv_pow]
  field_simp [Real.two_pi_pos.ne']

/-- The heat realizations vary continuously in the Schwartz topology,
including at zero heat time. -/
public theorem ou_heat_schwartz_continuous_orbit (h : SchwartzTestFn) (B : ℝ)
    (hSupport : ∀ q, ouAngularFourier h q ≠ 0 → euclidNorm q ≤ B) :
    ∃ v : ℝ → SchwartzTestFn, Continuous v ∧ ∀ u q,
      ouAngularFourier (v u) q = (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * ouAngularFourier h q := by
  choose v hv using fun u => ou_heat_schwartz_realization h B u hSupport
  refine ⟨v, ?_, hv⟩
  let W := fun u => (𝓕 ((v u).postcompCLM Complex.ofRealCLM) : SchwartzMap Space ℂ)
  let H : SchwartzMap Space ℂ := 𝓕 (h.postcompCLM Complex.ofRealCLM)
  have he (u : ℝ) (p : Space) : W u p = (ou_heat_spectral_factor u p : ℂ) * H p := by
    let q : Fin 4 → ℝ := (2 * Real.pi) • WithLp.ofLp p
    have hq : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 q : Space) = p := by
      change (2 * Real.pi)⁻¹ • ((2 * Real.pi) • p) = p
      rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    have hn : euclidNorm q = (2 * Real.pi) * ‖p‖ := by
      rw [covariance_euclidNorm_smul, abs_of_pos Real.two_pi_pos, ← ou_euclid_norm_withLp, WithLp.toLp_ofLp]
    simpa only [ouAngularFourier, hq, hn, mul_pow, W, H, ou_heat_spectral_factor] using hv u q
  have hC : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2) := by
    simp_rw [he]
    have hn : ContDiff ℝ ∞ (fun p : Space => ‖p‖ ^ 2) := contDiff_norm_sq ℝ
    have hq : ContDiff ℝ ∞ (fun z : ℝ × Space => (2 * Real.pi) ^ 2 * ‖z.2‖ ^ 2) :=
      (contDiff_const (c := (2 * Real.pi) ^ 2)).mul (hn.comp contDiff_snd)
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.neg.mul hq).exp).mul ((H.smooth ⊤).comp contDiff_snd)
  have hCompact := ou_angular_support_compact h B hSupport
  have hW : Continuous W := ou_compact_schwartz_family_continuous W hC _ hCompact fun u p hp => by
    rw [he, image_eq_zero_of_notMem_tsupport hp, mul_zero]
  let L : SchwartzMap Space ℂ →L[ℝ] SchwartzTestFn := SchwartzMap.postcompCLM Complex.reCLM
  have hInv : Continuous (𝓕⁻ : SchwartzMap Space ℂ → SchwartzMap Space ℂ) := (FourierTransform.fourierInvCLM ℝ (SchwartzMap Space ℂ)).continuous
  have hRec (u : ℝ) : L (𝓕⁻ (W u)) = v u := by
    unfold W
    rw [FourierTransform.fourierInv_fourier_eq]
    ext x
    rfl
  simpa only [Function.comp_def, hRec] using L.continuous.comp (hInv.comp hW)

end Phi44.Proofs
