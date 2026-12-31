module

public import KPZ.Statements.PathMass
public import KPZ.Defs.Noise
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Common.BridgeSampling
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Proposition 3.4 of the SHF paper: the retained mass is a function of the revealed data

`e^{G^{I∖R}}` has a version measurable for any σ-algebra `H` for which the law of ends is
measurable and which contains the noise outside `R` (the construction of `ratio_revealed_kernel`).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

open Removal

/-- A version of the mass `e^{G^{I∖R}}` measurable for `H`. -/
public theorem junction_mass_version {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s t : ℝ} (hst : s < t) {I R : Set ℝ} (hI : MeasurableSet I)
    (hR : MeasurableSet R) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {H : MeasurableSpace Ω} (hνH : Measurable[H] (fun ω => ν ω))
    (hExt : noiseSigma ξ (Rᶜ ×ˢ Set.univ) ≤ H) :
    ∃ M' : Ω → ℝ≥0∞, Measurable[H] M' ∧
      ∀ᵐ ω ∂P, M' ω = @mass η d v l Ω mΩ ξ (I \ R) s t ν ω := by
  let _ : MeasurableSpace Ω := mΩ
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨W, hW, -, hWae⟩ := slab_version hξ η hd hv hdl hst (hI.diff hR)
    (R := Rᶜ) (fun _ hx => hx.1.2) ν
  have hL : Measurable[H] (fun ω => (bridgeKernel s t ∘ₖ ν) ω) :=
    KPZ.measurable_bridgeKernel_comp ν s t hνH
  have hw : Measurable[H.prod inferInstance] (fun p : Ω × Path => W (p.2, p.1)) :=
    hW.comp (measurable_snd.prodMk (measurable_fst.mono le_rfl hExt))
  refine ⟨fun ω => ∫⁻ X, W (X, ω) ∂(bridgeKernel s t ∘ₖ ν) ω,
    Measurable.lintegral_kernel_prod_right'
      (κ := @kernelOn Ω Path mΩ _ H (bridgeKernel s t ∘ₖ ν) hL)
      (f := fun p : Ω × Path => W (p.2, p.1)) hw, ?_⟩
  filter_upwards [hWae] with ω hω
  rw [mass_eq_pathMass, Foundations.Measurability.pathMass_eq_lintegral_comp η ξ _ s t ν
    (G := 1) (fun ω => measurable_weight_section hξ.measurable_uncurry η hd hv hl (hI.diff hR) s t
      measurable_const ω) ω]
  refine lintegral_congr_ae (hω.mono fun X hX => ?_)
  simp only [hX, Pi.one_apply, one_mul]

end KPZ.SHF
