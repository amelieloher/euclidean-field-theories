module

public import Phi44.Statements.Foundations.P1b.Dynamics
import Phi44.Proofs.P1.Linear.BrownianField
import Phi44.Proofs.P1.Linear.ForcedHeat
import Phi44.Proofs.P1.Linear.InitialField
import Phi44.Proofs.P1.Linear.Isonormal
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Existence for the continuum linear dynamics

Use the product of the Gaussian free-field space from paper line 206 and
the continuum white-noise space. Apply the deterministic forced heat flow
to the continuous distribution-valued primitive of that noise.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Laplacian

namespace Phi44.Proofs

open Linear

/-- The linear dynamics of paper lines 203–206 has a tempered-distribution solution. -/
public theorem linearDynamicsExists_of (h : FreeFieldCovarianceIntegrable.Stmt) :
    LinearDynamicsExists.Stmt := by
  refine ⟨h, ?_⟩
  intro η ν hη hν
  obtain ⟨Ω₀, m₀, P₀, U, hP₀, hU, hG, hmean, hcov⟩ := exists_initialFreeField hν
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Lp ℝ 2 continuumNoiseIntensity) := by
    unfold continuumNoiseIntensity
    infer_instance
  obtain ⟨Ω₁, m₁, P₁, A, hP₁, hA⟩ := exists_isonormal (Lp ℝ 2 continuumNoiseIntensity)
  obtain ⟨B, hB, hB₀, hB_eq⟩ := exists_whiteNoisePrimitive A hA
  let P := P₀.prod P₁
  let ξ₁ := noiseFromIsonormal A
  let ξ (f : ℝ × Space → ℝ) (ω : Ω₀ × Ω₁) := ξ₁ f ω.2
  let c := η * ν
  let W (ω : Ω₀ × Ω₁) (t : ℝ) : RealDistribution := √(2 * η) • B t ω.2
  have hW (ω : Ω₀ × Ω₁) (f : SchwartzTestFn) : Continuous (fun t => W ω t f) := by
    simp only [W, smul_apply, smul_eq_mul]
    exact continuous_const.mul (hB ω.2 f)
  have hW₀ (ω : Ω₀ × Ω₁) : W ω 0 = 0 := by simp [W, hB₀]
  let D (t : ℝ) (ω : Ω₀ × Ω₁) := forcedHeat c (U ω.1) (W ω) (hW ω) t
  have hD₀ (ω : Ω₀ × Ω₁) : D 0 ω = U ω.1 := forcedHeat_zero c _ _ _ (hW₀ ω)
  have hξ₁ := isWhiteNoise_noiseFromIsonormal A hA
  have hf : MeasurePreserving (Prod.fst : Ω₀ × Ω₁ → Ω₀) P P₀ := measurePreserving_fst
  have hs : MeasurePreserving (Prod.snd : Ω₀ × Ω₁ → Ω₁) P P₁ := measurePreserving_snd
  refine ⟨Ω₀ × Ω₁, inferInstance, P, ξ, D, inferInstance, ?_⟩
  refine ⟨hη, hν, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun f hf' => (hξ₁.hasLaw f hf').comp hs.hasLaw,
      fun a f g hf' hg' => hs.quasiMeasurePreserving.ae_eq_comp (hξ₁.linear a f g hf' hg')⟩
  · constructor
    intro I
    have hg := hG.hasGaussianLaw I
    have : IsGaussian (P₀.map (fun ω (i : I) => U ω i)) := hg.isGaussian_map
    have hl : HasLaw (fun ω (i : I) => U ω.1 i) (P₀.map (fun ω (i : I) => U ω i)) P :=
      (⟨hg.aemeasurable, rfl⟩ : HasLaw _ _ _).fun_comp hf.hasLaw
    simp_rw [hD₀]
    exact hl.hasGaussianLaw
  · intro f
    simp_rw [hD₀]
    exact (hf.hasLaw.integral_comp (f := fun ω => U ω f)
      (((measurable_pi_apply f).comp hU).aestronglyMeasurable)).trans (hmean f)
  · intro f g
    simp_rw [hD₀]
    exact (hf.hasLaw.integral_comp (f := fun ω => U ω f * U ω g)
      ((((measurable_pi_apply f).comp hU).mul ((measurable_pi_apply g).comp hU)).aestronglyMeasurable)).trans (hcov f g)
  · simp_rw [hD₀]
    exact indepFun_prod hU (measurable_noiseFromIsonormal A)
  · exact ae_of_all _ fun ω f => (forcedHeat_continuous c (U ω.1) (W ω) (hW ω) f).continuousOn
  · intro f t ht
    have ht' := hs.quasiMeasurePreserving.ae_eq_comp (hB_eq t ht f)
    filter_upwards [ht'] with ω hω
    change B t ω.2 f = ξ₁ (timeTestFn t f) ω.2 at hω
    have hh := forcedHeat_integral_eq (mul_nonneg hη.le hν.le) (U ω.1) (W ω) (hW ω) f ht
    change D t ω f = U ω.1 f + (∫ s in (0 : ℝ)..t, D s ω (c • Δ f)) + W ω t f at hh
    rw [hD₀]
    simpa only [W, smul_apply, smul_eq_mul, hω, ξ, c] using hh

end Phi44.Proofs
