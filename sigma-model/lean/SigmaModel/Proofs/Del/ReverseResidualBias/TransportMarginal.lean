module

public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Recovering the transported residual density from one history atom

P2:L3800–3805 and P2:L3825–3835. A transport fixing the history coordinate
carries both the full residual marginal and the residual marginal on the
empty history atom. The source ratio between these marginals can be read
from the restricted history partition function.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelReverseResidualBias

/-- The residual marginal of a densitized joint draw, optionally restricted
to a measurable subset of the history coordinate. -/
theorem weighted_fibre_marginal {Q Γ : Type*} [MeasurableSpace Q] [MeasurableSpace Γ]
    (μ : Measure Q) [SFinite μ] (K : Kernel Q Γ) [IsSFiniteKernel K]
    (w : Q × Γ → ℝ≥0∞) (hw : Measurable w) {A : Set Γ} (hA : MeasurableSet A) :
    (((μ ⊗ₘ K).withDensity w).restrict (Prod.snd ⁻¹' A)).map Prod.fst =
      μ.withDensity (fun q => ∫⁻ γ in A, w (q, γ) ∂K q) := by
  ext B hB
  rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
    withDensity_apply _ ((measurable_fst hB).inter (measurable_snd hA)),
    withDensity_apply _ hB, ← lintegral_indicator ((measurable_fst hB).inter (measurable_snd hA)),
    Measure.lintegral_compProd ((hw.indicator
      ((measurable_fst hB).inter (measurable_snd hA)))),
    ← lintegral_indicator hB]
  refine lintegral_congr fun q => ?_
  by_cases hq : q ∈ B
  · rw [Set.indicator_of_mem hq, ← lintegral_indicator hA]
    refine lintegral_congr fun γ => ?_
    by_cases hγ : γ ∈ A
    · have hm : (q, γ) ∈ Prod.fst ⁻¹' B ∩ Prod.snd ⁻¹' A := ⟨hq, hγ⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hγ]
    · rw [Set.indicator_of_notMem (fun h => hγ h.2), Set.indicator_of_notMem hγ]
  · rw [Set.indicator_of_notMem hq]
    exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun γ =>
      Set.indicator_of_notMem (fun h => hq h.1) _)

/-- Transfer a relation between the full marginal and one history slice
along a transport that fixes the history coordinate. -/
theorem transport_fibre_marginal {Q Γ : Type*} [MeasurableSpace Q] [MeasurableSpace Γ]
    (P₀ P₁ : Measure (Q × Γ)) (T : Q ≃ᵐ Q) {A : Set Γ} (hA : MeasurableSet A)
    (hT : P₀.map (fun z => (T z.1, z.2)) = P₁)
    (b : Q → ℝ≥0∞) (hb : Measurable b)
    (hsrc : P₀.map Prod.fst = ((P₀.restrict (Prod.snd ⁻¹' A)).map Prod.fst).withDensity b) :
    P₁.map Prod.fst =
      ((P₁.restrict (Prod.snd ⁻¹' A)).map Prod.fst).withDensity (b ∘ T.symm) := by
  let S : Q × Γ → Q × Γ := fun z => (T z.1, z.2)
  have hS : Measurable S := (T.measurable.comp measurable_fst).prodMk measurable_snd
  have hs : MeasurableSet (Prod.snd ⁻¹' A : Set (Q × Γ)) := measurable_snd hA
  have hrestrict :
      P₁.restrict (Prod.snd ⁻¹' A) = (P₀.restrict (Prod.snd ⁻¹' A)).map S := by
    ext B hB
    rw [← hT, Measure.restrict_apply hB, Measure.map_apply hS (hB.inter hs),
      Measure.map_apply hS hB, Measure.restrict_apply (hS hB)]
    rfl
  have hmap (P : Measure (Q × Γ)) : (P.map S).map Prod.fst = (P.map Prod.fst).map T := by
    rw [Measure.map_map measurable_fst hS, Measure.map_map T.measurable measurable_fst]
    rfl
  rw [hrestrict, ← hT, hmap, hmap, hsrc]
  have hpres : MeasurePreserving T
      ((P₀.restrict (Prod.snd ⁻¹' A)).map Prod.fst)
      (((P₀.restrict (Prod.snd ⁻¹' A)).map Prod.fst).map T) := ⟨T.measurable, rfl⟩
  have hbT : Measurable (b ∘ T.symm) := hb.comp T.symm.measurable
  have hcomp : (b ∘ T.symm) ∘ T = b := by
    funext q
    simp
  simpa only [hcomp] using Bg.LawTower.map_withDensity_comp hpres hbT

/-- If the source marginal is a multiple of one history slice, its transported
marginal density can be read from the same slice of the target joint density. -/
theorem transported_marginal_density {Q Γ : Type*} [MeasurableSpace Q] [MeasurableSpace Γ]
    (P₀ : Measure (Q × Γ)) (μ : Measure Q) [SigmaFinite μ]
    (K : Kernel Q Γ) [IsSFiniteKernel K] (T : Q ≃ᵐ Q) {A : Set Γ}
    (hA : MeasurableSet A) (w : Q × Γ → ℝ≥0∞) (hw : Measurable w)
    (hT : P₀.map (fun z => (T z.1, z.2)) = (μ ⊗ₘ K).withDensity w)
    (b : Q → ℝ≥0∞) (hb : Measurable b)
    (hsrc : P₀.map Prod.fst = ((P₀.restrict (Prod.snd ⁻¹' A)).map Prod.fst).withDensity b) :
    ∀ᵐ q ∂μ, (∫⁻ γ, w (q, γ) ∂K q) = b (T.symm q) * ∫⁻ γ in A, w (q, γ) ∂K q := by
  have h := transport_fibre_marginal _ _ T hA hT b hb hsrc
  have h_univ := weighted_fibre_marginal μ K w hw MeasurableSet.univ
  rw [Set.preimage_univ, Measure.restrict_univ] at h_univ
  simp only [Measure.restrict_univ] at h_univ
  have hA' := weighted_fibre_marginal μ K w hw hA
  have hm := Measurable.lintegral_kernel_prod_right' (κ := K) hw
  have hmA : Measurable (fun q => ∫⁻ γ in A, w (q, γ) ∂K q) := by
    simp_rw [← lintegral_indicator hA]
    exact Measurable.lintegral_kernel_prod_right' (κ := K)
      (hw.indicator (measurable_snd hA))
  rw [h_univ, hA', ← withDensity_mul _ hmA (hb.comp T.symm.measurable)] at h
  have hae := (withDensity_eq_iff_of_sigmaFinite hm.aemeasurable
    (hmA.mul (hb.comp T.symm.measurable)).aemeasurable).1 h
  filter_upwards [hae] with q hq
  rw [hq, Pi.mul_apply, Function.comp_apply, mul_comm]

end SigmaModel.DelReverseResidualBias
