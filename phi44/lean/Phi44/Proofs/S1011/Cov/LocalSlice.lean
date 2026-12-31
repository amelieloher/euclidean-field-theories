module

public import Phi44.Proofs.S1011.Cov.PoissonResolvent
public import Phi44.Proofs.S1011.Cov.SliceSampling
public import Phi44.Proofs.S1011.Cov.SliceCauchy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-! Local regularity of the biased Poisson slice from the almost-everywhere
real-axis error, as in paper lines 3186–3210. -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Metric Set
open scoped Topology ContDiff

private theorem omega_ofReal (t : ℝ) :
    covariance_sliceOmega (t : ℂ) = (covariance_realSliceOmega t : ℂ) := by
  simp only [covariance_sliceOmega, covariance_realSliceOmega, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_cos]

private theorem continuous_realomega : Continuous covariance_realSliceOmega := by
  unfold covariance_realSliceOmega
  fun_prop

/-- At each separated point on a slice, quantitative bounds for the
derivatives of the canonical kernel representative follow from an
almost-everywhere bound on a real neighborhood. -/
public theorem covariance_local_slice
    (Θ : Measure ℝ) [IsFiniteMeasure Θ] {onRight : Prop}
    (hΘ : Θ (Ioo (-1 : ℝ) 1)ᶜ = 0) (hΘr : onRight → Θ (Iio 0) = 0)
    {G : ℝ → ℝ} (hG : ∀ᵐ t : ℝ, G t = ∫ w, poissonSliceKernel w t ∂Θ)
    {a b M t₀ ρ R S : ℝ} (ha : 0 < a) (hab : |b| ≤ a / 2)
    (hρ : 0 < ρ) (hR : 0 < R) (hR₁ : R ≤ 1) (hS : 0 < S)
    (hsep : 20 * ρ ≤ covariance_realSliceOmega t₀)
    (hsep' : ¬onRight → 20 * ρ ≤ 4 - covariance_realSliceOmega t₀)
    (hmap : 2 * R * (|Real.sin t₀| + R) ≤ ρ / 2)
    (hsample : Real.pi ^ 2 / 4 * ρ < S ^ 2) :
    let z (t : ℝ) := (covariance_realSliceOmega t - covariance_realSliceOmega t₀) / ρ
    let W (t : ℝ) := a + b * z t
    (∀ᵐ t : ℝ, |t - t₀| < S → |W t ^ 2 * G t - W t| ≤ M) →
    let F (t : ℝ) : ℂ := ((∫ w, poissonSliceKernel w t ∂Θ : ℝ) - (W t)⁻¹ : ℝ)
    ContDiffAt ℝ ∞ F t₀ ∧
      ∀ n : ℕ, ‖iteratedDeriv n F t₀‖ ≤ n.factorial * (404 * M / a ^ 2) / R ^ n := by
  intro z W htest F
  obtain ⟨μ, h, hμ, hh, hb, hres⟩ := covariance_poisson_resolvent Θ hΘ hΘr hρ hsep hsep'
  let : IsFiniteMeasure μ := hμ
  let Z (z : ℂ) := (covariance_sliceOmega z - covariance_sliceOmega (t₀ : ℂ)) / (ρ : ℂ)
  let Ω (z : ℂ) := (a : ℂ) + (b : ℂ) * Z z
  let Φ (z : ℂ) := covariance_sliceResolvent μ h (Z z) - (Ω z)⁻¹
  let E (t : ℝ) := covariance_sliceResidual μ h a b (Z (t : ℂ))
  have hz0 : z t₀ = 0 := by simp only [z, sub_self, zero_div]
  have hZ (t : ℝ) : Z (t : ℂ) = (z t : ℂ) := by
    simp only [Z, z, omega_ofReal, ofReal_div, ofReal_sub]
  have hΩ (t : ℝ) : Ω (t : ℂ) = (W t : ℂ) := by
    simp only [Ω, W, hZ, ofReal_add, ofReal_mul]
  have hfreq (t : ℝ) : covariance_realSliceOmega t₀ + ρ * z t = covariance_realSliceOmega t := by
    dsimp only [z]
    rw [mul_div_cancel₀ _ hρ.ne']
    ring
  have hre (t : ℝ) (ht : |z t| ≤ 2) : covariance_sliceResolvent μ h (Z (t : ℂ)) =
      ((∫ w, poissonSliceKernel w t ∂Θ : ℝ) : ℂ) := by
    rw [hZ, (hres (z t) ht).2, hfreq]
    rfl
  have hE (t : ℝ) (ht : |z t| ≤ 2) :
      E t = ((W t ^ 2 * (∫ w, poissonSliceKernel w t ∂Θ) - W t : ℝ) : ℂ) := by
    change Ω (t : ℂ) ^ 2 * covariance_sliceResolvent μ h (Z (t : ℂ)) - Ω (t : ℂ) = _
    rw [hΩ, hre t ht]
    push_cast
    rfl
  let U := {t : ℝ | |z t| < 2 ∧ |t - t₀| < S}
  have hzcont : Continuous z := (continuous_realomega.sub continuous_const).div_const _
  have hU : IsOpen U := (isOpen_lt hzcont.abs continuous_const).inter
    (isOpen_lt (continuous_id'.sub continuous_const).abs continuous_const)
  have hZcont : Continuous fun t : ℝ => Z (t : ℂ) := by
    simp_rw [hZ]
    exact continuous_ofReal.comp hzcont
  have hWcont : Continuous W := continuous_const.add (continuous_const.mul hzcont)
  have hc : ContinuousOn E U := by
    have hm : MapsTo (fun t : ℝ => Z (t : ℂ)) U (ball (0 : ℂ) 2) := by
      intro t ht
      change dist (Z (t : ℂ)) 0 < 2
      rw [dist_zero_right, hZ, norm_real, Real.norm_eq_abs]
      exact ht.1
    have hcomp := (covariance_sliceResolvent_differentiableOn μ hh hb).continuousOn.comp
      hZcont.continuousOn hm
    have hco : Continuous (fun t : ℝ => Ω (t : ℂ)) := by
      simp_rw [hΩ]
      exact continuous_ofReal.comp hWcont
    change ContinuousOn (fun t : ℝ => Ω (t : ℂ) ^ 2 * covariance_sliceResolvent μ h (Z (t : ℂ)) -
      Ω (t : ℂ)) U
    exact ((hco.continuousOn.pow 2).mul hcomp).sub hco.continuousOn
  have hEae : ∀ᵐ t : ℝ ∂volume.restrict U, max ‖E t‖ M = M := by
    filter_upwards [ae_restrict_of_ae htest, ae_restrict_of_ae hG, ae_restrict_mem hU.measurableSet]
      with t ht htG htU
    rw [hE t htU.1.le, ← htG, norm_real, Real.norm_eq_abs, max_eq_right (ht htU.2)]
  have hsamp (t : ℝ) (ht : t ∈ U) : ‖E t‖ ≤ M := by
    have he := Measure.eqOn_open_of_ae_eq hEae hU (hc.norm.sup continuousOn_const) continuousOn_const ht
    exact le_of_max_le_left he.le
  have htest0 : ‖covariance_sliceResidual μ h a b 0‖ ≤ M := by
    have ht : t₀ ∈ U := by simp only [U, mem_ofPred_eq, hz0, abs_zero, show (0 : ℝ) < 2 by norm_num,
      sub_self, true_and, hS]
    have he := hsamp t₀ ht
    change ‖covariance_sliceResidual μ h a b (Z (t₀ : ℂ))‖ ≤ M at he
    simpa only [hZ, hz0, ofReal_zero] using he
  have htestneg (e : ℝ) (he₀ : 0 ≤ e) (heρ : e ≤ ρ) :
      ‖covariance_sliceResidual μ h a b ((-e / ρ : ℝ) : ℂ)‖ ≤ M := by
    obtain ⟨t, ht, hts⟩ := covariance_slice_sample he₀ (heρ.trans (by linarith only [hsep, hρ]))
    have htz : z t = -e / ρ := by
      dsimp only [z]
      rw [ht]
      ring
    have htR : |t - t₀| < S := by
      apply (sq_lt_sq₀ (abs_nonneg _) hS.le).mp
      rw [sq_abs, ← neg_sub, neg_sq]
      exact (hts.trans (mul_le_mul_of_nonneg_left heρ (by positivity))).trans_lt hsample
    have htz' : |z t| ≤ 1 := by
      rw [htz, abs_div, abs_of_pos hρ, abs_neg, abs_of_nonneg he₀]
      exact (div_le_one hρ).mpr heρ
    have htU : t ∈ U := ⟨htz'.trans_lt (by norm_num), htR⟩
    have hh := hsamp t htU
    change ‖covariance_sliceResidual μ h a b (Z (t : ℂ))‖ ≤ M at hh
    rwa [hZ, htz] at hh
  have htest1 : ‖covariance_sliceResidual μ h a b (-1 / 2)‖ ≤ M := by
    have hh := htestneg (ρ / 2) (half_pos hρ).le (half_le_self hρ.le)
    have hrew : -(ρ / 2) / ρ = (-1 / 2 : ℝ) := by field_simp [hρ.ne']
    simpa only [hrew, ofReal_div, ofReal_neg, ofReal_ofNat, ofReal_one] using hh
  have htest2 : ‖covariance_sliceResidual μ h a b (-1)‖ ≤ M := by
    simpa only [neg_div, div_self hρ.ne', ofReal_neg, ofReal_one] using htestneg ρ hρ.le le_rfl
  obtain ⟨⟨O, hO, hOb, hΦ⟩, hder⟩ :=
    covariance_slice_cauchy μ hh hb ha hab hρ hR hR₁ hmap htest0 htest1 htest2
  have hPhi0 : (t₀ : ℂ) ∈ O := hOb (mem_closedBall_self hR.le)
  have han : AnalyticAt ℝ Φ (t₀ : ℂ) := ((hΦ.analyticOnNhd hO) _ hPhi0).restrictScalars
  have hreal : ContDiffAt ℝ ∞ (fun t : ℝ => Φ (t : ℂ)) t₀ :=
    han.contDiffAt.comp t₀ ofRealCLM.contDiff.contDiffAt
  have hnear : F =ᶠ[𝓝 t₀] fun t : ℝ => Φ (t : ℂ) := by
    have hn : {t : ℝ | |z t| < 2} ∈ 𝓝 t₀ :=
      (isOpen_lt hzcont.abs continuous_const).mem_nhds (by simp only [mem_ofPred_eq, hz0, abs_zero]; norm_num)
    filter_upwards [hn] with t ht
    change |z t| < 2 at ht
    change _ = covariance_sliceResolvent μ h (Z (t : ℂ)) - (Ω (t : ℂ))⁻¹
    rw [hre t ht.le, hΩ]
    simp only [F, ofReal_sub, ofReal_inv]
  exact ⟨hreal.congr_of_eventuallyEq hnear, fun n => by rw [hnear.iteratedDeriv_eq n]; exact hder n⟩

end Phi44.Proofs
