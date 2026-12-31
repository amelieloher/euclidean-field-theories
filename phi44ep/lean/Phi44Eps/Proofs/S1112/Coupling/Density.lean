module

public import Phi44Eps.Proofs.S9.BackwardPath.Spectrum
public import Phi44Eps.Proofs.Foundations.SmoothNoise.Kernels
public import Phi44Eps.Defs.S1112.ContinuumKernels
public import Phi44Eps.Proofs.S1112.Coupling.LatticeDrift
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S1112.Free.Increment
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.PathPosed.Systems
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The spectral densities of the two noises on the time interval `[0,1]`

Paper `paper/phi44eps.tex`, lines 3963–3974. With the time `t = 1 - ℓ^{-α}` for the length `ℓR`, `ℓ ∈ [1,∞)`, and the position `z = x/R`, the noise on the lattice and the noise on `ℝ³` have spectral densities `densL ε R` and `densS ε`
with respect to `dt dp` on `[0,1] × ℝ³` (`isDensity_densL`, `isDensity_densS`). The covariance on the lattice is `(ℓR)^β(ℓ'R)^β D_{max(ℓ,ℓ')R}` (`cov_densL`), and the noise on `ℝ³` is invariant under the change of the length (`cov_densS`).
The calculations of the densities at one length are those of `S9/BackwardPath/Spectrum` and `S9/BackwardPath/Noise`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.BackPath Phi44Eps.Proofs.SmoothNoise Phi44Eps.Proofs.ObsInnovation

/-- The density at one length scale, on the time interval `[0,1]`. -/
@[expose] noncomputable def densT (ε h : ℝ) (σ : Space → ℝ) (S : Set Space) (u : ℝ) (p : Space) : ℝ := if u < 1 then density ε h σ S u p else 0

/-- The density of the noise on the lattice. -/
@[expose] noncomputable def densL (ε R : ℝ) : ℝ → Space → ℝ := densT ε R lapSymbol brillouinZone

/-- The density of the noise on `ℝ³`. -/
@[expose] noncomputable def densS (ε : ℝ) : ℝ → Space → ℝ := densT ε 1 (fun p => ‖p‖ ^ 2) univ

section Spectral

variable {ε a R : ℝ}

theorem spectral_space (ε : ℝ) {a : ℝ} (ha : 0 < a) (R : ℝ) : IsSpectral (fun x : Space => x) (fun u x y => cutDensity ε u (x - y) / u) ε a R (fun p => ‖p‖ ^ 2) univ := by
  refine ⟨by fun_prop, MeasurableSet.univ, fun p _ => by linarith [sq_nonneg ‖p‖], fun u hu x y => ?_, fun x y => ?_⟩
  · have hu0 : 0 < u := ha.trans_le hu.1
    rw [FreeField.cutDensity_eq ε hu0]
    simp only [cutDensityFourier, specAmp, mul_assoc, integral_const_mul, indicator_univ, Pi.one_apply, one_mul]
    ring
  · refine ((PathPosed.continuousOn_cutDensity ε ha (x - y)).const_mul 2).congr fun u hu => ?_
    ring

theorem lapSymbol_lower {p : Space} (hp : p ∈ brillouinZone) : ‖p‖ ^ 2 / 4 ≤ lapSymbol p := by
  have h (k : Fin 3) : p k ^ 2 / 4 ≤ 2 * (1 - Real.cos (p k)) := by
    have h1 := Real.cos_le_one_sub_mul_cos_sq (x := p k) (abs_le.2 (hp k))
    have h2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
    have h3 : 1 / 16 * p k ^ 2 ≤ 1 / Real.pi ^ 2 * p k ^ 2 := by gcongr
    have h4 : 2 / Real.pi ^ 2 * p k ^ 2 = 2 * (1 / Real.pi ^ 2 * p k ^ 2) := by ring
    linarith
  rw [EuclideanSpace.norm_sq_eq, lapSymbol, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by simpa only [Real.norm_eq_abs, sq_abs] using h k

private theorem momentumDot_inner (p : Space) (x : Site) : momentumDot p x = ⟪p, siteToSpace x⟫ := by
  simp only [momentumDot, PiLp.inner_apply, siteToSpace, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem spectral_site (ε : ℝ) {a : ℝ} (ha : 0 < a) (R : ℝ) : IsSpectral siteToSpace (fun u x y => rate ε u * smoothingKernel u (x - y)) ε a R lapSymbol brillouinZone := by
  have hmeas : MeasurableSet brillouinZone := Fourier.isCompact_brillouinZone.measurableSet
  refine ⟨Fourier.continuous_lapSymbol.measurable, hmeas, fun p hp => lapSymbol_lower hp, fun u hu x y => ?_, fun x y => (continuousOn_density ε (x - y)).mono fun u hu => ha.trans_le hu.1⟩
  have e (p : Space) : specAmp ε u * (brillouinZone.indicator 1 p * Real.exp (-(u ^ 2 * lapSymbol p))) * Real.cos ⟪p, siteToSpace x - siteToSpace y⟫ =
      brillouinZone.indicator (fun p => specAmp ε u * (Real.exp (-(u ^ 2 * lapSymbol p)) * Real.cos ⟪p, siteToSpace x - siteToSpace y⟫)) p := by
    by_cases hp : p ∈ brillouinZone
    · simp only [indicator_of_mem hp, Pi.one_apply, one_mul, mul_assoc]
    · simp only [indicator_of_notMem hp, zero_mul, mul_zero]
  simp only [e]
  rw [integral_indicator hmeas, integral_const_mul]
  simp only [← Present.siteToSpace_sub, rate, smoothingKernel, heatKernel, laplaceKernel, specAmp, momentumDot_inner, neg_mul]
  ring

end Spectral

section Time

variable {ε h : ℝ}

private theorem alpha_pos (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : 0 < alphaExp ε := alphaExp_pos hε.1

theorem timeAt_lengthAt (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) {t : ℝ} (ht : t < 1) : timeAt ε h (lengthAt ε h t) = t := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < (1 - t) ^ (-(alphaExp ε)⁻¹) := Real.rpow_pos_of_pos h1 _
  have e : h / lengthAt ε h t = (1 - t) ^ (alphaExp ε)⁻¹ := by rw [lengthAt, Real.rpow_neg h1.le, div_mul_eq_div_div, div_self hh.ne', one_div, inv_inv]
  rw [timeAt, e, ← Real.rpow_mul h1.le, inv_mul_cancel₀ (alpha_pos hε).ne', Real.rpow_one, sub_sub_cancel]

theorem lengthAt_ge (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : h ≤ lengthAt ε h t := by
  have := lengthAt_mono hε hh ht.1 ht.2
  rwa [lengthAt_zero] at this

theorem lengthAt_eq_mul (ε h t : ℝ) : lengthAt ε h t = h * lengthAt ε 1 t := by rw [lengthAt, lengthAt, one_mul]

variable {X : Type} {pos : X → Space} {K : ℝ → X → X → ℝ} {a : ℝ} {σ : Space → ℝ} {S : Set Space}

/-- **The densities have bounded moments.** -/
theorem isDensity_densT (hK : ∀ R, IsSpectral pos K ε a R σ S) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) : IsDensity momentBound 0 1 volume (densT ε h σ S) := by
  refine ⟨?_, fun u p => ?_, fun u hu k => ?_⟩
  · have e : Function.uncurry (densT ε h σ S) = (Prod.fst ⁻¹' Iio 1).indicator (Function.uncurry (density ε h σ S)) := by
      funext x
      by_cases hx : x.1 < 1 <;> simp [densT, Function.uncurry, hx]
    rw [e]
    exact (measurable_density (hK 1)).indicator (measurable_fst measurableSet_Iio)
  · unfold densT
    split_ifs
    exacts [density_nonneg hε u p, le_rfl]
  · by_cases h1 : u < 1
    · simp only [densT, h1, ite_true]
      have h2 := lengthAt_ge hε hh ⟨hu.1, h1⟩
      exact integral_density_le (hK _) hε hh h2 (by rw [timeAt_lengthAt hε hh h1]; exact ⟨hu.1, le_rfl⟩) k
    · simp only [densT, h1, ite_false, mul_zero, integral_zero]
      exact ⟨integrable_zero _ _ _, integral_nonneg fun p => by positivity⟩

theorem isDensity_densS (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : IsDensity momentBound 0 1 volume (densS ε) := isDensity_densT (fun R => spectral_space ε one_pos R) hε one_pos

theorem isDensity_densL (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R : ℝ} (hR : 0 < R) : IsDensity momentBound 0 1 volume (densL ε R) := isDensity_densT (fun R' => spectral_site ε hR R') hε hR

/-- The integrals over the momenta are integrable in the time. -/
private theorem intervalIntegrable_density' {w : ℝ → Space → ℝ} {M : ℕ → ℝ} (hw : IsDensity M 0 1 (volume : Measure Space) w) (z : Space) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u => ∫ p, w u p * Real.cos ⟪p, z⟫) volume s t := by
  have hm : Measurable fun q : ℝ × Space => w q.1 q.2 * Real.cos ⟪q.2, z⟫ := hw.measurable.mul (by fun_prop)
  have h1 : IntegrableOn (fun u => ∫ p, w u p * Real.cos ⟪p, z⟫) (Icc 0 1) := by
    refine Integrable.mono' (g := fun _ => M 0) (integrable_const _) hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    obtain ⟨hi, hK⟩ := hw.moment u hu 0
    simp only [pow_zero, one_mul] at hi hK
    refine (norm_integral_le_of_norm_le hi (.of_forall fun p => ?_)).trans hK
    rw [norm_mul, Real.norm_of_nonneg (hw.nonneg u p)]
    exact mul_le_of_le_one_right (hw.nonneg u p) (Real.abs_cos_le_one _)
  exact (h1.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable

/-- **The covariance on `[0,1]`.** -/
private theorem cov_densT (hK : ∀ R, IsSpectral pos K ε a R σ S) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hh : 0 < h) (hah : a ≤ h) {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1) (x y : X) {D : ℝ}
    (hD : Tendsto (fun R => ∫ v in (max (lengthAt ε h t) (lengthAt ε h t'))..R, K v x y) atTop (𝓝 D)) :
    spectralNoiseCov volume (densT ε h σ S) 1 (t, h⁻¹ • pos x) (t', h⁻¹ • pos y) = h ^ bexp ε * h ^ bexp ε * D := by
  have hw := isDensity_densT hK hε hh
  have hτ : max t t' ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans (le_max_left _ _), (max_lt ht.2 ht'.2).le⟩
  let F : ℝ → ℝ := fun u => ∫ p, densT ε h σ S u p * Real.cos ⟪p, h⁻¹ • pos x - h⁻¹ • pos y⟫
  have hc : ContinuousOn (fun b => ∫ u in (max t t')..b, F u) (Icc 0 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (f := F) (a := max t t') (b₁ := 0) (b₂ := 1) (intervalIntegrable_density' hw _ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
      (by rwa [uIcc_of_le zero_le_one])
    rwa [uIcc_of_le zero_le_one] at h1
  -- the times of the lengths tend to one
  have hT : Tendsto (fun R => timeAt ε h R) atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun R : ℝ => (h / R) ^ alphaExp ε) atTop (𝓝 (0 ^ alphaExp ε)) := (tendsto_const_nhds.div_atTop tendsto_id).rpow_const (.inr (alpha_pos hε).le)
      rw [Real.zero_rpow (alpha_pos hε).ne'] at h1
      simpa [timeAt] using h1.const_sub 1
    · filter_upwards [eventually_ge_atTop h] with R hR
      exact ⟨(timeAt_mem hε hh ⟨hR, le_rfl⟩).1, (timeAt_lt_one hh (hh.trans_le hR)).le⟩
  have h2 : Tendsto (fun R => ∫ u in (max t t')..timeAt ε h R, F u) atTop (𝓝 (∫ u in (max t t')..1, F u)) := ((hc 1 ⟨zero_le_one, le_rfl⟩).tendsto).comp hT
  refine tendsto_nhds_unique h2 (((hD.const_mul (h ^ bexp ε * h ^ bexp ε)).congr' ?_))
  filter_upwards [eventually_ge_atTop (max (lengthAt ε h t) (lengthAt ε h t'))] with R hR
  have hR1 := (le_max_left _ _).trans hR
  have hR2 := (le_max_right _ _).trans hR
  have hhR := (lengthAt_ge hε hh ht).trans hR1
  have m1 : t ∈ Icc 0 (timeAt ε h R) := by
    have := timeAt_mem hε hh (v := lengthAt ε h t) ⟨lengthAt_ge hε hh ht, hR1⟩
    rwa [timeAt_lengthAt hε hh ht.2] at this
  have m2 : t' ∈ Icc 0 (timeAt ε h R) := by
    have := timeAt_mem hε hh (v := lengthAt ε h t') ⟨lengthAt_ge hε hh ht', hR2⟩
    rwa [timeAt_lengthAt hε hh ht'.2] at this
  have h3 := spectralNoiseCov_eq (hK R) hε hh hah hhR m1 m2 x y
  refine h3.symm.trans ?_
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hu1 : u < 1 := by
    rw [uIcc_of_le (max_le m1.2 m2.2)] at hu
    exact hu.2.trans_lt (timeAt_lt_one hh (hh.trans_le hhR))
  simp only [F, densT, hu1, ite_true]

/-- **The covariance of the noise on the lattice.** -/
theorem cov_densL (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R : ℝ} (hR : 0 < R) {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1) (x y : Site) :
    spectralNoiseCov volume (densL ε R) 1 (t, scaledSite R x) (t', scaledSite R y) = R ^ bexp ε * R ^ bexp ε * cutKernel ε (max (lengthAt ε R t) (lengthAt ε R t')) (x - y) := by
  refine cov_densT (fun R' => spectral_site ε hR R') hε hR le_rfl ht ht' x y ?_
  have h0 : 0 < max (lengthAt ε R t) (lengthAt ε R t') := (hR.trans_le (lengthAt_ge hε hR ht)).trans_le (le_max_left _ _)
  have h1 := (tendsto_cutKernel hε (fun R x hR => LatticeChain.cutKernel_nonneg hε hR x) (x - y)).const_sub (cutKernel ε (max (lengthAt ε R t) (lengthAt ε R t')) (x - y))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (max (lengthAt ε R t) (lengthAt ε R t'))] with R' hR'
  exact (integral_density hε h0 hR' (x - y)).symm

end Time

section Scaling

variable {ε : ℝ}

private theorem densS_scale (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {l : ℝ} (hl : 0 < l) (u : ℝ) (p : Space) : densS ε (l ^ (-alphaExp ε) * u + (1 - l ^ (-alphaExp ε))) p = densS ε u (l • p) := by
  have hc : 0 < l ^ (-alphaExp ε) := Real.rpow_pos_of_pos hl _
  have hα := alphaExp_pos hε.1
  have e1 : l ^ (-alphaExp ε) * u + (1 - l ^ (-alphaExp ε)) = 1 - l ^ (-alphaExp ε) * (1 - u) := by ring
  rw [e1, densS, densT, densT]
  by_cases hu : u < 1
  · have h1 : 0 < 1 - u := by linarith
    have h2 : 1 - l ^ (-alphaExp ε) * (1 - u) < 1 := by nlinarith
    have h3 : lengthAt ε 1 (1 - l ^ (-alphaExp ε) * (1 - u)) = l * lengthAt ε 1 u := by
      rw [lengthAt, lengthAt, sub_sub_cancel, Real.mul_rpow hc.le h1.le, ← Real.rpow_mul hl.le, neg_mul_neg, mul_inv_cancel₀ hα.ne', Real.rpow_one]
      ring
    rw [ite_eq_left hu, ite_eq_left h2, density, density, h3, inv_one, one_smul, one_smul, norm_smul, Real.norm_of_nonneg hl.le, indicator_univ]
    congr 4
    ring
  · have h1 : ¬1 - l ^ (-alphaExp ε) * (1 - u) < 1 := by
      have : l ^ (-alphaExp ε) * (1 - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
      linarith
    rw [ite_eq_right hu, ite_eq_right h1]

/-- **The noise on `ℝ³` does not change with the length.** -/
theorem cov_densS (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {l : ℝ} (hl : 0 < l) (t t' : ℝ) (y y' : Space) :
    l ^ bexp ε * l ^ bexp ε * spectralNoiseCov volume (densS ε) 1 (l ^ (-alphaExp ε) * t + (1 - l ^ (-alphaExp ε)), l • y) (l ^ (-alphaExp ε) * t' + (1 - l ^ (-alphaExp ε)), l • y') = spectralNoiseCov volume (densS ε) 1 (t, y) (t', y') := by
  have hc : 0 < l ^ (-alphaExp ε) := Real.rpow_pos_of_pos hl _
  set c := l ^ (-alphaExp ε) with hcd
  let F : ℝ → ℝ := fun u => ∫ p, densS ε u p * Real.cos ⟪p, l • y - l • y'⟫
  have h1 (u : ℝ) : F (c * u + (1 - c)) = (l ^ 3)⁻¹ * ∫ p, densS ε u p * Real.cos ⟪p, y - y'⟫ := by
    have h2 := Measure.integral_comp_smul (volume : Measure Space) (fun p => densS ε u p * Real.cos ⟪p, y - y'⟫) l
    rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only
    rw [densS_scale hε hl, ← smul_sub, real_inner_smul_right, real_inner_smul_left]
  have h3 : max (c * t + (1 - c)) (c * t' + (1 - c)) = c * max t t' + (1 - c) := by
    rw [max_add_add_right, mul_max_of_nonneg _ _ hc.le]
  have h4 := intervalIntegral.mul_integral_comp_mul_add (a := max t t') (b := 1) (f := F) c (1 - c)
  rw [mul_one, add_sub_cancel] at h4
  simp only [h1] at h4
  rw [intervalIntegral.integral_const_mul] at h4
  have h5 : l ^ bexp ε * l ^ bexp ε * (c * (l ^ 3)⁻¹) = 1 := by
    rw [hcd, ← Real.rpow_natCast l 3, ← Real.rpow_neg hl.le, ← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl, bexp]
    convert Real.rpow_zero l using 2
    push_cast
    ring
  rw [spectralNoiseCov, spectralNoiseCov]
  dsimp only
  rw [h3]
  refine (congrArg _ h4.symm).trans ?_
  linear_combination (∫ u in (max t t')..1, ∫ p, densS ε u p * Real.cos ⟪p, y - y'⟫) * h5

end Scaling

end Phi44Eps.Proofs.ObsCoupling
