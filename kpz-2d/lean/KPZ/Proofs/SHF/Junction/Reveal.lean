module

public import KPZ.Defs.SHF.Junction
public import KPZ.Statements.PathMass
public import KPZ.Proofs.Sec08.RemovalRatio.Reweight
public import KPZ.Proofs.Sec08.RemovalRatio.Tilted
public import Mathlib.Probability.Independence.Basic
import KPZ.Proofs.Sec08.RemovalRatio.State
import KPZ.Proofs.Sec08.RemovalRatio.StateTrim
import KPZ.Proofs.Sec08.RemovalRatio.Transition
import KPZ.Proofs.Sec08.RemovalRatio.Finiteness
import KPZ.Proofs.Sec08.RemovalRatio.Freeze
import KPZ.Proofs.Sec08.RemovalRatio.Conditional
import KPZ.Proofs.Sec08.RemovalRatio.MidpointLaw
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Common.BridgeSampling
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Theorem 3.1 of the SHF paper: revealing the noise off `J₀`

The first step of the proof of Theorem 3.1 (`paper-shf/sections/03-junction.tex`, Section 3.2):
given `F_{J₀} = 𝓗 ⊔ (noise off J₀)`, the law `𝐏^{I∖J₀}` is frozen, the noise during `J₀` is
fresh, and `Ξ = ∫ 𝒲_{I∩J₀} d𝐏^{I∖J₀}` (e.ratio). The law `𝐏^{I∖J₀}` is a mixture of bridges on
`J₀`, and `𝐏^I` is `𝐏^{I∖J₀}` reweighted by the fresh weight. The construction is the one of the
final removal step in the proof of Lemma 8.5 of the original paper (`removal_partRatio_of`), with `G = 1`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

open Removal

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}

/-- The mass is never `0`: the weight is positive and the bridge mixture is a probability. -/
public theorem junction_mass_ne_zero {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : Measurable (Function.uncurry ξ)) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] (ω : Ω) :
    mass η d v ξ I s t ν ω ≠ 0 := by
  rw [mass_eq_pathMass]
  intro h
  have h' := (pathMass_eq_zero_iff hξ η hd hv hl hI s t ν (G := 1) measurable_const ω).1 h
  have : (ae ((bridgeKernel s t ∘ₖ ν) ω)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨X, hX⟩ := h'.exists
  simp at hX

/-- Where the mass is positive and finite, the law of the path is the reweighted bridge mixture. -/
public theorem junction_reweighted_eq_pathLaw {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : Measurable (Function.uncurry ξ)) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] (ω : Ω)
    (h0 : mass η d v ξ I s t ν ω ≠ 0) (htop : mass η d v ξ I s t ν ω ≠ ⊤) :
    reweightedLaw ((bridgeKernel s t ∘ₖ ν) ω) (fun X =>
      (1 : Path → ℝ≥0∞) X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) =
      pathLaw η d v ξ I s t ν ω := by
  have hZ : (∫⁻ X, (1 : Path → ℝ≥0∞) X *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂(bridgeKernel s t ∘ₖ ν) ω) =
      mass η d v ξ I s t ν ω := by
    rw [mass_eq_pathMass, Foundations.Measurability.pathMass_eq_lintegral_comp η ξ I s t ν
      (G := 1) (fun ω => measurable_weight_section hξ η hd hv hl hI s t measurable_const ω) ω]
  have hne : ¬ (mass η d v ξ I s t ν ω = 0 ∨ mass η d v ξ I s t ν ω = ⊤) := by
    rintro (h | h)
    · exact h0 h
    · exact htop h
  simp only [reweightedLaw]
  rw [hZ]
  simp only [hne, ↓reduceIte]
  simp only [pathLaw, pathMeasure, Pi.one_apply, one_mul]

/-- **Revealing the noise off `J₀`** (proof of Theorem 3.1, Section 3.2). Given the setting of a
removal, with `H' = 𝓗 ⊔ (noise off J₀)` and `C = (noise during J₀)`: `H'` and `C` are
independent; there is an `H'`-measurable Markov kernel `K` equal almost surely to `𝐏^{I∖J₀}`,
whose piece on `J₀ = [a₀, a₀ + 2h]` (`a₀ = a + (b-a)/4`, `h = (b-a)/4`) is a mixture of bridges;
and a `C`-measurable version `W` of the weight `𝒲_{I∩J₀}` with `Ξ = ∫ W dK` and
`𝐏^I = K` reweighted by `W`, almost surely. All masses are almost surely positive and finite. -/
public theorem junction_reveal {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 < v) (hdl : ENNReal.ofReal d ≤ l) {I : Set ℝ} {s t : ℝ}
    (hst : s < t) (hI : MeasurableSet I) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {a b : ℝ} (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}) (hνH : Measurable[𝓗.1] (fun ω => ν ω))
    (hExt : noiseSigma ξ ((Set.Icc a b)ᶜ ×ˢ Set.univ) ≤ 𝓗.1)
    (hInd : Indep 𝓗.1 (noiseSigma ξ (Set.Icc a b ×ˢ Set.univ)) P)
    (hmass : ∀ᵐ ω ∂P, mass η d v ξ I s t ν ω ≠ ⊤) :
    𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ) ≤ mΩ ∧
    noiseSigma ξ (middleHalf a b ×ˢ Set.univ) ≤ mΩ ∧
    Indep (𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ))
      (noiseSigma ξ (middleHalf a b ×ˢ Set.univ)) P ∧
    ∃ K : Kernel Ω Path, IsMarkovKernel K ∧
      Measurable[𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ)] (fun ω => K ω) ∧
    ∃ W : Path × Ω → ℝ≥0∞,
      Measurable[(inferInstance : MeasurableSpace Path).prod
        (noiseSigma ξ (middleHalf a b ×ˢ Set.univ))] W ∧
      (∀ X, (fun ω => W (X, ω)) =ᵐ[P]
        fun ω => ENNReal.ofReal (weight η d v ξ ((I ∩ middleHalf a b) ∩ Set.Icc s t) X ω)) ∧
      (∀ᵐ ω ∂P, K ω = pathLaw η d v ξ (I \ middleHalf a b) s t ν ω) ∧
      (∀ᵐ ω ∂P, mass η d v ξ I s t ν ω / mass η d v ξ (I \ middleHalf a b) s t ν ω =
        ∫⁻ X, W (X, ω) ∂K ω) ∧
      (∀ᵐ ω ∂P, reweightedLaw (K ω) (fun X => W (X, ω)) = pathLaw η d v ξ I s t ν ω) ∧
      (∀ᵐ ω ∂P, (K ω).map (Path.clamp (a + (b - a) / 4) (a + (b - a) / 4 + 2 * ((b - a) / 4))) =
        tiltedBridgeKernel (a + (b - a) / 4) ((b - a) / 4) none ∘ₘ (K ω).map
          (fun X => (X (a + (b - a) / 4), X (a + (b - a) / 4 + 2 * ((b - a) / 4))))) ∧
      (∀ᵐ ω ∂P, mass η d v ξ I s t ν ω ≠ 0 ∧ mass η d v ξ I s t ν ω ≠ ⊤ ∧
        mass η d v ξ (I \ middleHalf a b) s t ν ω ≠ 0 ∧
        mass η d v ξ (I \ middleHalf a b) s t ν ω ≠ ⊤) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hJ₀m : MeasurableSet (middleHalf a b) := measurableSet_Icc
  have hJ₀J : middleHalf a b ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hH' : 𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ) ≤ mΩ :=
    sup_le 𝓗.2 (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)
  have hCf : noiseSigma ξ (middleHalf a b ×ˢ Set.univ) ≤ mΩ :=
    Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hInd' := ratio_indep_reveal hξ.toIsWhiteNoise 𝓗.2 measurableSet_Icc hJ₀m hJ₀J hExt hInd
  have hνH' := hνH.mono (show 𝓗.1 ≤ 𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ) from
    le_sup_left) le_rfl
  have hExt' : noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ) ≤
      𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ) := le_sup_right
  obtain ⟨K, hMark, hKm, hKeq⟩ := ratio_revealed_kernel hξ η hd hv.le hdl hst hI hJ₀m ν hH'
    hνH' hExt' (G := 1) measurable_const
  have hmassI : ∀ᵐ ω ∂P, pathMass η d v ξ I s t ν 1 ω ≠ 0 ∧
      pathMass η d v ξ I s t ν 1 ω ≠ ⊤ := by
    filter_upwards [hmass] with ω hω
    rw [← mass_eq_pathMass]
    exact ⟨junction_mass_ne_zero hξ.measurable_uncurry η hd hv.le hl hI s t ν ω, hω⟩
  have hfin := ratio_mass_retained hξ η hd hv hdl hst hI hJ₀m ν hH' hνH' hExt' hInd'
    (G := 1) measurable_const hmassI
  obtain ⟨W, hW, hWfix, hWae⟩ := slab_version hξ η hd hv.le hdl hst (hI.inter hJ₀m)
    (R := middleHalf a b) (fun _ hx => hx.1.2) ν
  have hWm := ratio_regional_measurable hCf hW
  have hWae' : ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s t ∘ₖ ν) ω,
      W (X, ω) = ENNReal.ofReal
        (weight η d v ξ ((I ∩ (middleHalf a b \ ∅)) ∩ Set.Icc s t) X ω) := by
    simpa only [Set.sdiff_empty] using hWae
  have hmassI' : ∀ᵐ ω ∂P, pathMass η d v ξ (I \ ∅) s t ν 1 ω ≠ 0 ∧
      pathMass η d v ξ (I \ ∅) s t ν 1 ω ≠ ⊤ := by
    simpa only [Set.sdiff_empty] using hmassI
  have htrans := ratio_transition hξ η hd hv.le hdl hst hI hJ₀m MeasurableSet.empty
    (Set.empty_subset _) ν (G := 1) measurable_const hWm hWae' hfin hmassI'
  have hmid : middleHalf a b =
      Set.Icc (a + (b - a) / 4) (a + (b - a) / 4 + 2 * ((b - a) / 4)) := by
    unfold middleHalf
    congr 1
    ring
  have hKeq' := hKeq
  have hfin' := hfin
  rw [hmid] at hKeq' hfin'
  have htrim := ratio_state_trim hξ η hd hv.le hdl (s := s) (a := a + (b - a) / 4)
    (h := (b - a) / 4) (t := t) (by linarith) (by linarith) (by linarith) hI ν none
    (G := 1) (Gleft := 1) (Gright := 1) measurable_const measurable_const measurable_const
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      simp [midpointInsertion]) K hKeq' hfin'
  refine ⟨hH', hCf, hInd', K, hMark, hKm, W, hW, hWfix, ?_, ?_, ?_, htrim, ?_⟩
  · filter_upwards [hKeq, hfin] with ω hKω hfω
    rw [← mass_eq_pathMass] at hfω
    rw [hKω]
    exact junction_reweighted_eq_pathLaw hξ.measurable_uncurry η hd hv.le hl (hI.diff hJ₀m) s t
      ν ω hfω.1 hfω.2
  · filter_upwards [htrans, hKeq] with ω ht hKω
    obtain ⟨h1, -⟩ := ht
    simp only [Set.sdiff_empty] at h1
    rw [hKω, h1, mass_eq_pathMass, mass_eq_pathMass]
  · filter_upwards [htrans, hKeq, hmassI] with ω ht hKω hmω
    obtain ⟨-, h2⟩ := ht
    simp only [Set.sdiff_empty] at h2
    rw [← mass_eq_pathMass] at hmω
    rw [hKω, h2]
    exact junction_reweighted_eq_pathLaw hξ.measurable_uncurry η hd hv.le hl hI s t
      ν ω hmω.1 hmω.2
  · filter_upwards [hmassI, hfin] with ω hmω hfω
    rw [← mass_eq_pathMass] at hmω hfω
    exact ⟨hmω.1, hmω.2, hfω.1, hfω.2⟩

end KPZ.SHF
