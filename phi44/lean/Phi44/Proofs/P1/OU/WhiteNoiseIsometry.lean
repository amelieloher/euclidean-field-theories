module

public import Phi44.Defs.P1b.Noise
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# L² testing of continuum white noise

The white-noise terms of the weak equation (e.linear) are continuous
under L² approximation of the space-time test. This allows time-step
approximations of a deterministic moving test on the noise side.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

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

end Phi44.Proofs
