module

public import Phi44.Proofs.P1.OU.MovingNoiseTests
import Phi44.Proofs.P1.OU.LinearWeakIncrements
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# L² convergence of the moving continuum noise tests

Continuity of the Schwartz orbit gives a uniform L² modulus on its
compact time interval. Integrating the square of this modulus in time
bounds the left-step approximation error.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Phi44.Proofs

private theorem ou_lpNorm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem ou_schwartz_lp_energy (v : SchwartzTestFn) :
    ‖v.toLp 2 volume‖ ^ 2 = ∫ y, v y ^ 2 := by
  rw [SchwartzMap.toLp, Lp.norm_toLp, toReal_eLpNorm]
  exact ou_lpNorm_sq_eq_integral v.continuous.aestronglyMeasurable

private theorem ou_space_time_energy {a b C : ℝ} (hC : 0 ≤ C) {F : ℝ × Space → ℝ}
    (hF : AEStronglyMeasurable F continuumNoiseIntensity)
    (hs : ∀ s, Integrable (fun y => F (s, y) ^ 2))
    (hbound : ∀ s, (∫ y, F (s, y) ^ 2) ≤ (Ioc a b).indicator (fun _ => C) s) :
    MemLp F 2 continuumNoiseIntensity ∧
      lpNorm F 2 continuumNoiseIntensity ^ 2 ≤ C * |b| + C * |a| := by
  let m := (volume : Measure ℝ).restrict (Ici 0)
  let A := (Ioc a b).indicator fun _ => C
  have hvol : (volume : Measure ℝ) (Ioc a b) ≠ ⊤ := by simp [Real.volume_Ioc]
  have hAint : Integrable A m :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (ne_top_of_le_ne_top hvol (Measure.restrict_apply_le _ _)))
  have he (s : ℝ) : ∫ y, ‖F (s, y) ^ 2‖ = ∫ y, F (s, y) ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => Real.norm_of_nonneg (sq_nonneg (F (s, y)))
  have hE : Integrable (fun z => F z ^ 2) (m.prod volume) := by
    refine (integrable_prod_iff (hF.pow 2)).mpr ⟨Eventually.of_forall hs, ?_⟩
    refine hAint.mono' (hF.pow 2).norm.integral_prod_right' ?_
    refine Eventually.of_forall fun s => ?_
    change ‖∫ y, ‖F (s, y) ^ 2‖‖ ≤ A s
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), he]
    exact hbound s
  refine ⟨(memLp_two_iff_integrable_sq hF).mpr hE, ?_⟩
  rw [ou_lpNorm_sq_eq_integral hF, continuumNoiseIntensity, integral_prod _ hE]
  apply (integral_mono_ae hE.integral_prod_left hAint (Eventually.of_forall hbound)).trans
  unfold A
  rw [integral_indicator_const C measurableSet_Ioc, smul_eq_mul, mul_comm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hC
  refine (ENNReal.toReal_mono hvol (Measure.restrict_apply_le _ _)).trans ?_
  rw [Real.volume_Ioc]
  by_cases hab : a ≤ b
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    linarith [le_abs_self b, neg_abs_le a]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge hab)), ENNReal.toReal_zero]
    positivity

/-- The moving Schwartz test belongs to space-time L². -/
public theorem ou_moving_noise_memLp {a b : ℝ} {v : ℝ → SchwartzTestFn}
    (hv : ContinuousOn v (Icc a b)) : MemLp (ouMovingNoise a b v) 2 continuumNoiseIntensity := by
  let J := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Space)
  have hc : ContinuousOn (fun s => ‖J (v s)‖ ^ 2) (Icc a b) :=
    ((J.continuous.comp_continuousOn hv).norm).pow 2
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hs (s : ℝ) : Integrable (fun y => ouMovingNoise a b v (s, y) ^ 2) := by
    by_cases h : s ∈ Ioc a b
    · simpa [ouMovingNoise, h] using
        (memLp_two_iff_integrable_sq (v s).continuous.aestronglyMeasurable).mp ((v s).memLp 2)
    · simp [ouMovingNoise, h]
  refine (ou_space_time_energy (a := a) (b := b) (le_max_right B 0)
    (ou_moving_noise_measurable hv).aestronglyMeasurable hs ?_).1
  intro s
  by_cases h : s ∈ Ioc a b
  · simp only [ouMovingNoise, mem_prod, h, mem_univ, and_self, indicator_of_mem]
    rw [← ou_schwartz_lp_energy]
    exact (hB ⟨s, ⟨h.1.le, h.2⟩, rfl⟩).trans (le_max_left B 0)
  · simp [ouMovingNoise, h]

/-- The left-step noise tests converge to the genuine moving test in
space-time L² when the mesh tends to zero. -/
public theorem ou_moving_noise_step_limit {a b : ℝ} (ha : 0 ≤ a)
    {v : ℝ → SchwartzTestFn} (hv : ContinuousOn v (Icc a b))
    (t : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (ht : ∀ n, Monotone (t n))
    (hzero : ∀ n, t n 0 = a) (hlast : ∀ n, t n (N n) = b)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k < N n, t n (k + 1) - t n k < δ) :
    Tendsto (fun n => lpNorm (ouMovingStep (t n) (N n) v - ouMovingNoise a b v)
      2 continuumNoiseIntensity) atTop (𝓝 0) := by
  let J := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Space)
  have hc : ContinuousOn (J ∘ v) (Icc a b) := J.continuous.comp_continuousOn hv
  have huc := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hc)
  let M := |b| + |a|
  have hM : 0 ≤ M := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let e := ε / (M + 1)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, hmod⟩ := huc e he
  filter_upwards [hmesh δ hδ] with n hn
  let F := ouMovingStep (t n) (N n) v - ouMovingNoise a b v
  have hmemStep : MemLp (ouMovingStep (t n) (N n) v) 2 continuumNoiseIntensity := by
    unfold ouMovingStep
    exact memLp_finsetSum' _ fun _ _ =>
      (ou_continuum_time_test_memLp _ _).sub (ou_continuum_time_test_memLp _ _)
  have hF := (hmemStep.sub (ou_moving_noise_memLp hv)).aestronglyMeasurable
  have hslice (s : ℝ) :
      ∃ w : SchwartzTestFn, (∀ y, F (s, y) = w y) ∧
        ‖w.toLp 2 volume‖ ^ 2 ≤ (Ioc a b).indicator (fun _ => e ^ 2) s := by
    by_cases hs : s ∈ Ioc a b
    · obtain ⟨k, hk, hks, hstep⟩ := ou_moving_step_at_time (t n) (ht n) (hzero n ▸ ha) (N n) v
        (hzero n ▸ hlast n ▸ hs)
      refine ⟨v (t n k) - v s, fun y => ?_, ?_⟩
      · change ouMovingStep (t n) (N n) v (s, y) - ouMovingNoise a b v (s, y) = _
        rw [hstep]
        simp [ouMovingNoise, hs]
      · have hk₁ : a ≤ t n k := hzero n ▸ ht n (Nat.zero_le k)
        have hk₂ : t n k ≤ b := hlast n ▸ ht n hk.le
        have hclose : dist (t n k) s < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hks.1.le)]
          linarith [hn k hk, hks.2]
        have hsmall := hmod (t n k) ⟨hk₁, hk₂⟩ s ⟨hs.1.le, hs.2⟩ hclose
        rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, ← map_sub] at hsmall
        rw [indicator_of_mem hs]
        exact pow_le_pow_left₀ (norm_nonneg _) hsmall.le 2
    · refine ⟨0, fun y => ?_, by
        rw [indicator_of_notMem hs, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_zero, norm_zero]
        norm_num⟩
      change ouMovingStep (t n) (N n) v (s, y) - ouMovingNoise a b v (s, y) = _
      rw [ou_moving_step_off_interval (t n) (ht n) (N n) v (hzero n ▸ hlast n ▸ hs)]
      simp [ouMovingNoise, hs]
  have hi (s : ℝ) : Integrable (fun y => F (s, y) ^ 2) := by
    obtain ⟨w, hw, _⟩ := hslice s
    simpa only [hw] using
      (memLp_two_iff_integrable_sq w.continuous.aestronglyMeasurable).mp (w.memLp 2)
  have hE := (ou_space_time_energy (a := a) (b := b) (F := F) (sq_nonneg e) hF hi (fun s => by
    obtain ⟨w, hw, hle⟩ := hslice s
    simpa only [hw, ou_schwartz_lp_energy] using hle)).2
  have hsq : e ^ 2 * M < ε ^ 2 := by
    unfold e
    rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (M + 1) ^ 2)]
    exact mul_lt_mul_of_pos_left (by nlinarith : M < (M + 1) ^ 2) (by positivity)
  rw [dist_zero_right, Real.norm_of_nonneg lpNorm_nonneg]
  change lpNorm F 2 continuumNoiseIntensity < ε
  nlinarith [lpNorm_nonneg (f := F) (p := 2) (μ := continuumNoiseIntensity),
    show lpNorm F 2 continuumNoiseIntensity ^ 2 ≤ e ^ 2 * M by
      simpa only [M, mul_add, Real.norm_eq_abs] using hE]

end Phi44.Proofs
