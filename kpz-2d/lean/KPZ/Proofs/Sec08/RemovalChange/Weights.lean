module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Locality.Bridge
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight

/-!
# Regional versions and the factorization of bridge weights

The weights in Section 8.5 can be split along a measurable time set, even for
random end points. The all-kernel clause of bridge-weight locality permits replacing each
factor by its corresponding regional version.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

open Foundations.Measurability Foundations.Regional

/-- Turn the endpoint and bridge almost-everywhere assertions into a statement for the mixture. -/
private theorem ae_mix {Ω : Type} [MeasurableSpace Ω] (ν : Kernel Ω (Plane × Plane))
    [IsMarkovKernel ν] (s t : ℝ) (ω : Ω) {p : Path → Prop} (hp : MeasurableSet {X | p X})
    (h : ∀ᵐ z ∂ν ω, ∀ᵐ X ∂bridge s t z.1 z.2, p X) :
    ∀ᵐ X ∂(bridgeKernel s t ∘ₖ ν) ω, p X :=
  Kernel.ae_comp_of_ae_ae hp (by simpa only [bridgeKernel_apply] using h)

/-- Regional weight, with both its fixed-path and mixed-bridge identifications. -/
public theorem slab_version {Ω : Type} [mΩ : MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {s t : ℝ} (hst : s < t)
    {I R : Set ℝ} (hI : MeasurableSet I) (hIR : I ∩ Set.Icc s t ⊆ R)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    ∃ W : Path × Ω → ℝ≥0∞,
      Measurable[(inferInstance : MeasurableSpace Path).prod (noiseSigma ξ (R ×ˢ Set.univ))] W ∧
      (∀ X, (fun ω => W (X, ω)) =ᵐ[P]
        fun ω => ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) ∧
      ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s t ∘ₖ ν) ω,
        W (X, ω) = ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) := by
  obtain ⟨W, hW, hfixed, hmix⟩ := Foundations.bridgeWeightLocality η d v l hd hv hdl Ω P ξ hξ
    I hI s t hst (fun _ => Set.univ) (fun _ => isClosed_univ)
  have hsub : {p : ℝ × Plane | p.1 ∈ I ∩ Set.Icc s t ∧
      ∃ b ∈ (Set.univ : Set Plane), torusNorm l (p.2 - b) ≤ d / 8} ⊆ R ×ˢ Set.univ :=
    fun p hp => ⟨hIR hp.1, Set.mem_univ _⟩
  have hm : Measurable[(inferInstance : MeasurableSpace Path).prod
      (noiseSigma ξ (R ×ˢ Set.univ))] W :=
    hW.comp (measurable_fst.prodMk (measurable_snd.mono (by rfl) (noiseSigma_mono hsub)))
  refine ⟨W, hm, fun X => ?_, ?_⟩
  · simpa only [Set.mem_univ, implies_true, Set.ofPred_true, Set.indicator_univ] using hfixed X
  · filter_upwards [hmix ν inferInstance] with ω hω
    apply ae_mix ν s t ω
    · exact measurableSet_eq_fun
        (hm.comp (measurable_id.prodMk measurable_const))
        (ENNReal.measurable_ofReal.comp
          (measurable_weight_path η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
            hξ.measurable_uncurry (hI.inter measurableSet_Icc)
            ((Metric.isBounded_Icc s t).subset Set.inter_subset_right) ω))
    · simpa only [Set.mem_univ, implies_true, Set.ofPred_true, Set.indicator_univ] using hω

private theorem factor_weight {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) {d v : ℝ} {A B : Set ℝ}
    (hB : MeasurableSet B) (hfA : volume A < ⊤) (hfB : volume B < ⊤)
    (hAB : Disjoint A B) (X : Path) (ω : Ω)
    (h : ξ (pathProfile η d v l (A ∪ B) X) ω =
      ξ (pathProfile η d v l A X) ω + ξ (pathProfile η d v l B X) ω) :
    weight η d v ξ (A ∪ B) X ω = weight η d v ξ A X ω * weight η d v ξ B X ω := by
  unfold weight
  rw [h, measure_union hAB hB, ENNReal.toReal_add hfA.ne hfB.ne, ← Real.exp_add]
  congr 1
  ring

/-- Split the active set into retained and removed times along paths under the mixture. -/
public theorem weight_split {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) {s t : ℝ} (hst : s < t)
    {I R : Set ℝ} (hI : MeasurableSet I) (hR : MeasurableSet R)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s t ∘ₖ ν) ω,
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) =
        ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s t) X ω) *
        ENNReal.ofReal (weight η d v ξ ((I ∩ R) ∩ Set.Icc s t) X ω) := by
  let A := (I \ R) ∩ Set.Icc s t
  let B := (I ∩ R) ∩ Set.Icc s t
  have hA : MeasurableSet A := (hI.diff hR).inter measurableSet_Icc
  have hB : MeasurableSet B := (hI.inter hR).inter measurableSet_Icc
  have hb (J : Set ℝ) (hJ : J ⊆ Set.Icc s t) : Bornology.IsBounded J :=
    (Metric.isBounded_Icc s t).subset hJ
  have hfA : volume A < ⊤ := (hb A Set.inter_subset_right).measure_lt_top
  have hfB : volume B < ⊤ := (hb B Set.inter_subset_right).measure_lt_top
  have hdAB : Disjoint A B := Set.disjoint_left.2 fun _ hx hy => hx.1.2 hy.1.2
  have hu : A ∪ B = I ∩ Set.Icc s t := by
    ext x
    by_cases hx : x ∈ R <;> simp [A, B, hx]
  have hw (J : Set ℝ) (hJ : MeasurableSet J) (hsub : J ⊆ Set.Icc s t) (ω : Ω) :
      Measurable fun X => ENNReal.ofReal (weight η d v ξ J X ω) :=
    ENNReal.measurable_ofReal.comp
      (measurable_weight_path η hd hv hl hξ.measurable_uncurry hJ (hb J hsub) ω)
  filter_upwards [Foundations.additivityAlongBridges η d v l hd hv hl Ω P ξ hξ
    A B hA hB hfA hfB hdAB s t hst ν inferInstance] with ω hω
  apply ae_mix ν s t ω
  · exact measurableSet_eq_fun (hw _ (hI.inter measurableSet_Icc) Set.inter_subset_right ω)
      ((hw A hA Set.inter_subset_right ω).mul (hw B hB Set.inter_subset_right ω))
  · filter_upwards [hω] with z hz
    filter_upwards [hz] with X hX
    rw [← hu, factor_weight η hB hfA hfB hdAB X ω hX,
      ENNReal.ofReal_mul (show 0 ≤ weight η d v ξ A X ω from (Real.exp_pos _).le)]

end KPZ.Removal
