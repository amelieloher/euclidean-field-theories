module

import KPZ.Proofs.Common.BridgeSampling
public import KPZ.Statements.Sec08.Removal
public import KPZ.Proofs.Sec08.RemovalRatio.Reweight
import KPZ.Proofs.Sec08.RemovalRatio.Finiteness
public import KPZ.Proofs.Sec08.RemovalRatio.Tilted
import KPZ.Proofs.Sec08.RemovalRatio.Trim
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Common.Bridge

/-!
# The revealed path kernel

A regional version of the exterior weight gives a measurable probability
kernel for the law on paths in Step 1 of the proof of Lemma 8.5.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

open Foundations.Measurability

/-- The probability kernel with only the exterior active weights included.
Its identity with the original weight is an almost sure identity on the
bridge mixture, including random endpoint laws. -/
public theorem ratio_revealed_kernel {Ω : Type} [mΩ : MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {s t : ℝ} (hst : s < t) {I R : Set ℝ} (hI : MeasurableSet I) (hR : MeasurableSet R)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {H : MeasurableSpace Ω} (hH : H ≤ mΩ) (hνH : Measurable[H] (fun ω => ν ω))
    (hExt : noiseSigma ξ (Rᶜ ×ˢ Set.univ) ≤ H) {G : Path → ℝ≥0∞} (hG : Measurable G) :
    ∃ K : @Kernel Ω Path mΩ _, IsMarkovKernel K ∧ Measurable[H] (fun ω => K ω) ∧
      ∀ᵐ ω ∂P, K ω = reweightedLaw ((bridgeKernel s t ∘ₖ ν) ω) (fun X =>
        G X * ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s t) X ω)) := by
  let _ : MeasurableSpace Ω := mΩ
  let L := bridgeKernel s t ∘ₖ ν
  obtain ⟨W, hW, -, hWae⟩ := slab_version hξ η hd hv hdl hst (hI.diff hR)
    (R := Rᶜ) (fun _ hx => hx.1.2) ν
  have hL : Measurable[H] (fun ω => L ω) := KPZ.measurable_bridgeKernel_comp ν s t hνH
  let w (p : Ω × Path) := G p.2 * W (p.2, p.1)
  have hw : Measurable[H.prod inferInstance] w := (hG.comp measurable_snd).mul
    (hW.comp (measurable_snd.prodMk (measurable_fst.mono le_rfl hExt)))
  let K' (ω : Ω) := reweightedLaw (L ω) (fun X => w (ω, X))
  have hK' : Measurable[H] K' :=
    @measurable_reweightedLaw Ω Path H _ (@kernelOn Ω Path mΩ _ H L hL) _ _ hw
  let K : Kernel Ω Path := ⟨K', hK'.mono hH le_rfl⟩
  refine ⟨K, ⟨fun ω => reweightedLaw_probability (L ω) _⟩, hK', ?_⟩
  filter_upwards [hWae] with ω hω
  have hae : (fun X => w (ω, X)) =ᵐ[L ω] fun X =>
      G X * ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s t) X ω) :=
    hω.mono fun X hX => congrArg (G X * ·) hX
  change reweightedLaw _ _ = reweightedLaw _ _
  have hs : (∫⁻ X, w (ω, X) ∂L ω) = ∫⁻ X, G X *
      ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s t) X ω) ∂L ω :=
    lintegral_congr_ae hae
  dsimp only [reweightedLaw]
  rw [hs, withDensity_congr_ae hae]

/-- Recover the path mass as an integral against the original bridge mixture. -/
public theorem ratio_pathMass_eq {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : Measurable (Function.uncurry ξ))
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {s t : ℝ} {I : Set ℝ} (hI : MeasurableSet I) (ν : Kernel Ω (Plane × Plane))
    [IsMarkovKernel ν] {G : Path → ℝ≥0∞} (hG : Measurable G) (ω : Ω) :
    pathMass η d v ξ I s t ν G ω =
      ∫⁻ X, G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)
        ∂(bridgeKernel s t ∘ₖ ν) ω := by
  apply pathMass_eq_lintegral_comp
  intro u
  exact (measurable_factor η hd hv hl hξ hI s t hG).comp (measurable_id.prodMk (measurable_const (a := u)))

/-- Normalisation of a reweighting commutes with the trim identity. -/
public theorem ratio_reweighted_trim {s a h t : ℝ} (hsa : s < a) (hh : 0 < h) (hbt : a + 2 * h < t)
    (q : Option Plane) (ν : Measure (Plane × Plane)) [IsProbabilityMeasure ν]
    {L R : Path → ℝ≥0∞} (hL : Measurable L) (hR : Measurable R)
    {w : Path → ℝ≥0∞}
    (hw : w =ᵐ[bridgeKernel s t ∘ₘ ν] fun X => L (Path.clamp s a X) *
      R (Path.clamp (a + 2 * h) t X) * midpointInsertion q (a + h) X)
    (hw0 : (∫⁻ X, w X ∂(bridgeKernel s t ∘ₘ ν)) ≠ 0)
    (hwt : (∫⁻ X, w X ∂(bridgeKernel s t ∘ₘ ν)) ≠ ⊤) :
    let ρ := reweightedLaw (bridgeKernel s t ∘ₘ ν) w
    ρ.map (Path.clamp a (a + 2 * h)) =
      tiltedBridgeKernel a h q ∘ₘ ρ.map (fun X => (X a, X (a + 2 * h))) := by
  intro ρ
  let e (X : Path) := (X a, X (a + 2 * h))
  have he : Measurable e := (ContinuousMap.measurable_eval _).prodMk (ContinuousMap.measurable_eval _)
  let Z := ∫⁻ X, w X ∂(bridgeKernel s t ∘ₘ ν)
  let ρ₀ := (bridgeKernel s t ∘ₘ ν).withDensity w
  have hρ : ρ = Z⁻¹ • ρ₀ := by
    change (ite (Z = 0 ∨ Z = ⊤) _ _) = _
    rw [ite_eq_right (not_or_intro hw0 hwt)]
  have he' : ρ₀.map (Path.clamp a (a + 2 * h)) =
      tiltedBridgeKernel a h q ∘ₘ ρ₀.map e := by
    dsimp only [ρ₀, e]
    rw [withDensity_congr_ae hw]
    exact ratio_trim_tilted hsa hh hbt q ν hL hR
  change ρ.map (Path.clamp a (a + 2 * h)) = tiltedBridgeKernel a h q ∘ₘ ρ.map e
  rw [hρ, Measure.map_smul _ (KPZ.measurable_clamp _ _).aemeasurable, Measure.map_smul _
    he.aemeasurable, he',
    Measure.bind_smul _ _ (tiltedBridgeKernel a h q).aemeasurable]

end KPZ.Removal
