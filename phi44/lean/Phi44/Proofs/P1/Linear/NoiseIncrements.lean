module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Phi44.Defs.P1b.Dynamics
public import Phi44.Defs.P1b.Noise
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Continuum noise tests and weak increments
-/

section

/-!
# L² testing of continuum white noise

The white-noise terms of the weak equation (e.linear) are continuous
under L² approximation of the space-time test. This allows time-step
approximations of a deterministic moving test on the noise side.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Phi44.Proofs.Linear

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {ν : Measure T} {P : Measure Ω}
  {ξ : (T → ℝ) → Ω → ℝ}

/-- The square moment of a white-noise test is the genuine L² energy
of that test. -/
public theorem ou_white_noise_energy (hξ : IsWhiteNoise ν ξ P) {f : T → ℝ} (hf : MemLp f 2 ν) :
    MemLp (ξ f) 2 P ∧ (∫ ω, ξ f ω ^ 2 ∂P) = ∫ x, f x ^ 2 ∂ν := by
  let v := (∫ x, f x ^ 2 ∂ν).toNNReal
  have hLaw := hξ.hasLaw f hf
  have hX : MemLp (ξ f) 2 P := by
    have hh : MemLp id 2 (P.map (ξ f)) := by
      rw [hLaw.map_eq]
      exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
    exact hh.comp_of_map hLaw.aemeasurable
  have hGaussian : (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
    have hh := variance_fun_id_gaussianReal (μ := 0) (v := v)
    have hz : (∫ x : ℝ, x ∂gaussianReal 0 v) = 0 := integral_id_gaussianReal
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable, hz] at hh
    simpa only [sub_zero] using hh
  refine ⟨hX, ?_⟩
  rw [← integral_map (f := fun x : ℝ => x ^ 2) hLaw.aemeasurable ((continuous_id.pow 2).aestronglyMeasurable),
    hLaw.map_eq, hGaussian]
  exact Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)

/-- The L² distance of two white-noise evaluations is the L² distance of
their deterministic tests. -/
public theorem ou_white_noise_L2_isometry (hξ : IsWhiteNoise ν ξ P)
    {f k : T → ℝ} (hf : MemLp f 2 ν) (hk : MemLp k 2 ν) :
    lpNorm (ξ f - ξ k) 2 P = lpNorm (f - k) 2 ν := by
  have he : (-1 : ℝ) • k + f = f - k := by
    simp only [neg_smul, one_smul, sub_eq_add_neg, add_comm]
  have hEq : ξ (f - k) =ᵐ[P] ξ f - ξ k := by
    have hh := hξ.linear (-1) k f hk hf
    rw [he] at hh
    filter_upwards [hh] with ω hω
    change ξ (f - k) ω = ξ f ω - ξ k ω
    rw [hω]
    ring
  obtain ⟨hL, hE⟩ := ou_white_noise_energy hξ (hf.sub hk)
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hEq, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hL.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (hf.sub hk).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hE]

/-- Passing deterministic L² convergence through the white noise gives
mean-square convergence of the random evaluations. -/
public theorem ou_white_noise_L2_limit {ι : Type*} {l : Filter ι}
    (hξ : IsWhiteNoise ν ξ P) (u : ι → T → ℝ) (f : T → ℝ)
    (hu : ∀ i, MemLp (u i) 2 ν) (hf : MemLp f 2 ν)
    (hlim : Tendsto (fun i => lpNorm (u i - f) 2 ν) l (𝓝 0)) :
    Tendsto (fun i => lpNorm (ξ (u i) - ξ f) 2 P) l (𝓝 0) :=
  hlim.congr fun i => (ou_white_noise_L2_isometry hξ (hu i) hf).symm

end Phi44.Proofs.Linear

end

section

/-!
# Finite sums and almost sure subsequences for white-noise tests
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Phi44.Proofs.Linear

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {ν : Measure T} {P : Measure Ω}
  {ξ : (T → ℝ) → Ω → ℝ}

/-- Linearity on a finite family of square-integrable tests holds on one
full-measure event. -/
public theorem ou_white_noise_finset_sum (hξ : IsWhiteNoise ν ξ P) {ι : Type*}
    (s : Finset ι) (f : ι → T → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 ν) :
    ∀ᵐ ω ∂P, ξ (∑ i ∈ s, f i) ω = ∑ i ∈ s, ξ (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hh := hξ.linear (-1) 0 0 MemLp.zero MemLp.zero
      rw [smul_zero, zero_add] at hh
      simp only [Finset.sum_empty]
      filter_upwards [hh] with ω hω
      change ξ 0 ω = -1 * ξ 0 ω + ξ 0 ω at hω
      linarith
  | insert j s hj ih =>
      have hs : ∀ i ∈ s, MemLp (f i) 2 ν := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hh := hξ.linear 1 (f j) (∑ i ∈ s, f i) (hf j (Finset.mem_insert_self _ _))
        (memLp_finsetSum' s hs)
      rw [one_smul] at hh
      filter_upwards [hh, ih hs] with ω hω hsum
      simpa only [Finset.sum_insert hj, one_mul, hsum] using hω

/-- A deterministic L² convergence of the tests has a subsequence
with almost sure convergence of their white-noise evaluations. -/
public theorem ou_white_noise_ae_subsequence (hξ : IsWhiteNoise ν ξ P)
    (u : ℕ → T → ℝ) (f : T → ℝ) (hu : ∀ n, MemLp (u n) 2 ν) (hf : MemLp f 2 ν)
    (hlim : Tendsto (fun n => lpNorm (u n - f) 2 ν) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P,
      Tendsto (fun i => ξ (u (ns i)) ω) atTop (𝓝 (ξ f ω)) := by
  have he := (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp
    (ou_white_noise_L2_limit hξ u f hu hf hlim)
  have heq (n : ℕ) : ENNReal.ofReal (lpNorm (ξ (u n) - ξ f) 2 P) =
      eLpNorm (ξ (u n) - ξ f) 2 P :=
    ofReal_lpNorm ((ou_white_noise_energy hξ (hu n)).1.sub (ou_white_noise_energy hξ hf).1)
  simp only [Function.comp_def, heq, ENNReal.ofReal_zero] at he
  exact (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) he).exists_seq_tendsto_ae

end Phi44.Proofs.Linear

end

section

/-!
# Weak continuum equation on time subintervals

The difference of the two cumulative white-noise tests is square
integrable. Subtract the equations at the endpoints on a common
full-measure event using the continuous tested paths.
-/

open Filter MeasureTheory Set
open scoped Laplacian

namespace Phi44.Proofs.Linear

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution}
  {η ν : ℝ}

/-- The cumulative white-noise test in the weak equation belongs to L². -/
public theorem ou_continuum_time_test_memLp (t : ℝ) (f : SchwartzTestFn) :
    MemLp (timeTestFn t f) 2 continuumNoiseIntensity := by
  let m := (volume : Measure ℝ).restrict (Ici 0)
  let A : ℝ → ℝ := (Icc 0 t).indicator 1
  have hA : Measurable A := measurable_const.indicator measurableSet_Icc
  have hAint : Integrable A m := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const ?_)
    exact ne_top_of_le_ne_top (by simp : (volume : Measure ℝ) (Icc 0 t) ≠ ⊤)
      (Measure.restrict_apply_le _ _)
  have he : ∀ s, A s ^ 2 = A s := by
    intro s
    by_cases hs : s ∈ Icc 0 t <;> simp [A, hs]
  have hi : Integrable (fun y => f y ^ 2) (volume : Measure Space) :=
    (memLp_two_iff_integrable_sq f.continuous.aestronglyMeasurable).mp (f.memLp 2)
  change MemLp (fun z : ℝ × Space => A z.1 * f z.2) 2 (m.prod volume)
  refine (memLp_two_iff_integrable_sq
    ((hA.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable).mpr ?_
  change Integrable (fun z : ℝ × Space => (A z.1 * f z.2) ^ 2) (m.prod volume)
  simpa only [mul_pow, he] using (hAint.mul_prod hi)

/-- Subtracting two fixed-test equations gives the weak equation on a
subinterval with the corresponding white-noise increment. -/
public theorem ou_linear_weak_increment (h : IsLinearSolution η ν ξ D P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : SchwartzTestFn) :
    ∀ᵐ ω ∂P, D b ω f - D a ω f =
      (∫ s in a..b, D s ω ((η * ν) • Δ f)) +
        √(2 * η) * ξ (timeTestFn b f - timeTestFn a f) ω := by
  have hnoise := h.noise.linear (-1) (timeTestFn a f) (timeTestFn b f)
    (ou_continuum_time_test_memLp a f) (ou_continuum_time_test_memLp b f)
  rw [show (-1 : ℝ) • timeTestFn a f + timeTestFn b f = timeTestFn b f - timeTestFn a f by
    simp [sub_eq_add_neg, add_comm]] at hnoise
  filter_upwards [h.integral_eq f a ha, h.integral_eq f b (ha.trans hab), h.continuous, hnoise]
    with ω hwa hwb hwc hwn
  have hI {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable (fun s => D s ω ((η * ν) • Δ f)) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact (hwc _).mono fun _ hs => hu.trans hs.1
  change ξ (timeTestFn b f - timeTestFn a f) ω =
    -1 * ξ (timeTestFn a f) ω + ξ (timeTestFn b f) ω at hwn
  rw [hwb, hwa, hwn, ← intervalIntegral.integral_add_adjacent_intervals (hI le_rfl ha) (hI ha hab)]
  ring

end Phi44.Proofs.Linear

end
