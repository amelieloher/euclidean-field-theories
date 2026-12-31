module

import KPZ.Proofs.Common.NoiseRegions
public import KPZ.Defs.Bridge
public import KPZ.Proofs.Sec08.RemovalRatio.Reweight
public import Mathlib.Probability.Independence.Basic
import KPZ.Proofs.Sec08.RemovalRatio.Freeze
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Conditional pair observables of a reveal

Realize the conditional expectations in Steps 2–4 as set lower integrals and
freeze the old path kernel against an independent copy of the fresh noise.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- An observable averaged over two copies of a probability kernel is measurable. -/
public theorem ratio_measurable_pair_observable {Ω : Type} [MeasurableSpace Ω]
    (K : Kernel Ω Path) [IsMarkovKernel K] {F : Path × Path → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable (fun ω => ∫⁻ p, F p ∂(K ω).prod (K ω)) := by
  have h := hF.lintegral_kernel (κ := K ×ₖ K)
  simpa only [Kernel.prod_apply] using h

/-- Freeze a statistic of the fresh mass and of the reweighted pair law. -/
public theorem ratio_conditional_update {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {H C : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hC : C ≤ mΩ) (hind : Indep H C P)
    (K : @Kernel Ω Path mΩ _) [IsMarkovKernel K] (hK : Measurable[H] (fun ω => K ω))
    {W : Path × Ω → ℝ≥0∞} (hW : Measurable[(inferInstance : MeasurableSpace Path).prod C] W)
    {F : Path × Path → ℝ≥0∞} (hF : Measurable F)
    {f : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f)
    {M : Ω → ℝ≥0∞} {B : Set Ω} (hB : MeasurableSet[H] B)
    (hbound : ∀ᵐ ω ∂P,
      (∫⁻ ω', f ((∫⁻ X, W (X, ω') ∂K ω),
        (∫⁻ p, F p ∂(reweightedLaw (K ω) (fun X => W (X, ω'))).prod
          (reweightedLaw (K ω) (fun X => W (X, ω'))))) ∂P) ≤ M ω) :
    (∫⁻ ω in B, f ((∫⁻ X, W (X, ω) ∂K ω),
      (∫⁻ p, F p ∂(reweightedLaw (K ω) (fun X => W (X, ω))).prod
        (reweightedLaw (K ω) (fun X => W (X, ω))))) ∂P) ≤ ∫⁻ ω in B, M ω ∂P := by
  let _ : MeasurableSpace (Ω × Ω) := H.prod C
  let L : Kernel[H.prod C] (Ω × Ω) Path :=
    (@kernelOn Ω Path mΩ _ H K hK).comap Prod.fst measurable_fst
  have : IsMarkovKernel L := Kernel.IsMarkovKernel.comap _ _
  let w (p : (Ω × Ω) × Path) := W (p.2, p.1.2)
  have hw : Measurable[(H.prod C).prod inferInstance] w :=
    hW.comp (measurable_snd.prodMk measurable_fst.snd)
  let Q (p : Ω × Ω) := ∫⁻ X, w (p, X) ∂L p
  have hQ : Measurable[H.prod C] Q := hw.lintegral_kernel_prod_right'
  let n (p : Ω × Ω) := reweightedLaw (L p) (fun X => w (p, X))
  have hn : Measurable[H.prod C] n := measurable_reweightedLaw L hw
  let N : Kernel[H.prod C] (Ω × Ω) Path := ⟨n, hn⟩
  have : IsMarkovKernel N := ⟨fun p => by
    change IsProbabilityMeasure (reweightedLaw (L p) (fun X => w (p, X)))
    exact reweightedLaw_probability (L p) _⟩
  let V (p : Ω × Ω) := ∫⁻ x, F x ∂(N p).prod (N p)
  have hV : Measurable[H.prod C] V := ratio_measurable_pair_observable N hF
  let g (p : Ω × Ω) := f (Q p, V p)
  have hg : Measurable[H.prod C] g := hf.comp (hQ.prodMk hV)
  change (∫⁻ ω in B, g (ω, ω) ∂P) ≤ _
  rw [KPZ.lintegral_diagonal_of_indep hH hC hind hg hB]
  exact lintegral_mono_ae (ae_restrict_of_ae hbound)

/-- Measurability in the ambient sample space of a function of the fresh noise. -/
public theorem ratio_regional_measurable {Ω : Type} {mΩ C : MeasurableSpace Ω} {X : Type}
    [mX : MeasurableSpace X] (hC : C ≤ mΩ) {W : X × Ω → ℝ≥0∞}
    (hW : Measurable[mX.prod C] W) : Measurable[mX.prod mΩ] W := by
  have hid : @Measurable (X × Ω) (X × Ω) (mX.prod mΩ) (mX.prod C) id :=
    (@measurable_fst X Ω mX mΩ).prodMk ((measurable_id'' hC).comp (@measurable_snd X Ω mX mΩ))
  exact hW.comp hid

end KPZ.Removal
