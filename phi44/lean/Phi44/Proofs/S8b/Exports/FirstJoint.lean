module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Phi44.Proofs.S8b.Exports.Posterior
import Phi44.Proofs.S8b.Exports.PosteriorMarginal
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Disintegrating the joint law of the spins and first observation

The conditional variance argument in Proposition 8.22, paper lines
2652–2656, uses the joint law rather than only the posterior marginal.
-/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

/-- The first observation disintegration applies to any nonnegative
measurable function of the spins and the observation. -/
public theorem exports_first_joint_lintegral (hD : FlowDomain.Stmt) (hChain : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) :
    let N := levelSide Q b M 0
    ∀ F : TorusField N × TorusField N → ℝ≥0∞, Measurable F →
      (∫⁻ p, F (p.1, smoothing N *ᵥ p.1 + p.2) ∂((spinLaw b Q M mass g).prod (noiseLaw N))) =
        ∫⁻ u, ∫⁻ φ, F (φ, u) ∂spinConditionalLaw N mass g u ∂levelLaw b Q M mass g 0 := by
  intro N F hF
  let μ := spinLaw b Q M mass g
  let γ := noiseLaw N
  let ν := levelLaw b Q M mass g 0
  let e (p : TorusField N × TorusField N) := (smoothing N *ᵥ p.1 + p.2, p.1)
  have he : Measurable e := by unfold e Matrix.mulVec dotProduct; fun_prop
  let κ : Kernel (TorusField N) (TorusField N) :=
    ⟨spinConditionalLaw N mass g, exports_spinConditionalLaw_measurable mass g⟩
  let : IsMarkovKernel κ := ⟨fun u => ((hD b Q M mass g hg).2.1 u).isProbabilityMeasure⟩
  let : IsProbabilityMeasure μ := (hD b Q M mass g hg).1.isProbabilityMeasure
  let : IsProbabilityMeasure γ := by unfold γ noiseLaw; infer_instance
  let : IsProbabilityMeasure ν := ((hD b Q M mass g hg).2.2.1 0 (Nat.zero_le M)).isProbabilityMeasure
  have hν : ν = firstObservationLaw N mass g := (hChain b Q M mass g hg).2.2.2.1
  have hj : (μ.prod γ).map e = ν ⊗ₘ κ := by
    ext s hs
    let T (p : TorusField N × TorusField N) := s.indicator (1 : TorusField N × TorusField N → ℝ) p.swap
    have hT : Measurable T := (measurable_const.indicator hs).comp measurable_swap
    have hTb : ∃ c : ℝ, ∀ p, |T p| ≤ c := by
      refine ⟨1, fun p => ?_⟩
      by_cases hp : p.swap ∈ s <;> simp [T, hp]
    have hPost := (firstObservationPosterior N mass g hg).2.2 T hT hTb
    simp_rw [← exports_spinConditionalLaw_eq_firstPosterior] at hPost
    have hleft : (∫ p, T (p.1, smoothing N *ᵥ p.1 + p.2) ∂(μ.prod γ)) =
        ((μ.prod γ).map e).real s := by
      rw [← integral_indicator_one hs]
      exact (integral_map (f := s.indicator (1 : TorusField N × TorusField N → ℝ))
        he.aemeasurable (measurable_const.indicator hs).aestronglyMeasurable).symm
    have hright (u : TorusField N) : (∫ φ, T (φ, u) ∂κ u) = (κ u).real (Prod.mk u ⁻¹' s) := by
      rw [← integral_indicator_one (measurable_prodMk_left hs)]
      rfl
    have hreal :
        ((μ.prod γ).map e).real s = ∫ u, (κ u).real (Prod.mk u ⁻¹' s) ∂ν := by
      rw [hν, ← hleft]
      change _ = ∫ u, (κ u).real (Prod.mk u ⁻¹' s) ∂firstObservationLaw N mass g
      change (∫ p, T (p.1, smoothing N *ᵥ p.1 + p.2) ∂(μ.prod γ)) =
        ∫ u, ∫ φ, T (φ, u) ∂κ u ∂firstObservationLaw N mass g at hPost
      simpa only [hright] using hPost
    have hmeas : Measurable (fun u => κ u (Prod.mk u ⁻¹' s)) :=
      κ.measurable_kernel_prodMk_left hs
    have hn : ((μ.prod γ).map e) s ≠ ⊤ := measure_ne_top _ _
    rw [Measure.compProd_apply hs, ← ofReal_measureReal hn, hreal]
    change ENNReal.ofReal (∫ u : TorusField N, ((κ u) (Prod.mk u ⁻¹' s)).toReal ∂ν) =
      ∫⁻ u : TorusField N, (κ u) (Prod.mk u ⁻¹' s) ∂ν
    rw [integral_toReal hmeas.aemeasurable]
    · rw [ENNReal.ofReal_toReal]
      exact ((lintegral_mono (fun _ => prob_le_one) : (∫⁻ u, κ u (Prod.mk u ⁻¹' s) ∂ν) ≤
        ∫⁻ _ : TorusField N, 1 ∂ν).trans_lt (by simp)).ne
    · exact ae_of_all _ fun u => measure_lt_top (κ u) _
  have hh := Measure.lintegral_compProd (μ := ν) (κ := κ)
    (f := fun p : TorusField N × TorusField N => F p.swap) (hF.comp measurable_swap)
  rw [← hj] at hh
  refine (lintegral_map (f := fun p : TorusField N × TorusField N => F p.swap)
    (hF.comp measurable_swap) he).symm.trans ?_
  exact hh

end Phi44.Proofs
