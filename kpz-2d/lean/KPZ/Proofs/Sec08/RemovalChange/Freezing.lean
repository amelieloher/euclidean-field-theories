module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Foundations.Probability.Freezing

/-!
# Freezing the retained noise in a mixed bridge integral

The endpoint kernel can be read on a smaller sigma-algebra once its measures are measurable
there. Independence then allows the two noise arguments to be integrated separately.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- View a kernel on a smaller sigma-algebra on which its measure-valued map is measurable. -/
@[expose] public def kernelOn {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    (H : MeasurableSpace Ω) (K : @Kernel Ω X mΩ _) (hK : Measurable[H] (fun ω => K ω)) :
    Kernel[H] Ω X :=
  ⟨K, hK⟩

public instance {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {H : MeasurableSpace Ω} {K : @Kernel Ω X mΩ _} [IsMarkovKernel K]
    (hK : Measurable[H] (fun ω => K ω)) : IsMarkovKernel (@kernelOn Ω X mΩ _ H K hK) :=
  ⟨fun ω => (inferInstance : IsProbabilityMeasure (K ω))⟩

/-- Integrating a path against a kernel on the first noise coordinate preserves joint
measurability in the two coordinates. -/
public theorem measurable_split_integral {Ω X : Type} [mX : MeasurableSpace X]
    {H C : MeasurableSpace Ω} (K : Kernel[H] Ω X) [IsMarkovKernel K]
    {f : Ω × X → ℝ≥0∞} (hf : Measurable[H.prod mX] f)
    {w : X × Ω → ℝ≥0∞} (hw : Measurable[mX.prod C] w) :
    Measurable[H.prod C] (fun p : Ω × Ω => ∫⁻ x, f (p.1, x) * w (x, p.2) ∂K p.1) := by
  let L : Kernel[H.prod C] (Ω × Ω) X := K.comap Prod.fst measurable_fst
  have : IsMarkovKernel L := Kernel.IsMarkovKernel.comap _ _
  exact Measurable.lintegral_kernel_prod_right' (κ := L)
    ((hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hw.comp (measurable_snd.prodMk measurable_fst.snd)))

/-- Independent replacement of the second noise argument inside a lower integral. -/
public theorem lintegral_diagonal {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {H C : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hC : C ≤ mΩ) (hind : Indep H C P)
    {F : Ω × Ω → ℝ≥0∞} (hF : Measurable[H.prod C] F) :
    (∫⁻ ω, F (ω, ω) ∂P) = ∫⁻ ω, ∫⁻ ω', F (ω, ω') ∂P ∂P := by
  let ν : @Measure Ω C := @Measure.map Ω Ω mΩ C id P
  have h := (@Foundations.freezing Ω Ω mΩ C P _ id (measurable_id'' hC)
    ν rfl H hH (by simpa only [MeasurableSpace.comap_id] using hind)).1 F hF
      Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ, id_eq] at h
  refine h.trans (lintegral_congr fun ω => ?_)
  have hsection : Measurable[C] (fun y => F (ω, y)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact @lintegral_map Ω Ω mΩ C P _ id hsection (measurable_id'' hC)

/-- A jointly measurable property holding on the diagonal holds almost surely after independent
replacement of the second noise argument. -/
public theorem ae_split_of_ae_diagonal {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {H C : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hC : C ≤ mΩ) (hind : Indep H C P)
    {S : Set (Ω × Ω)} (hS : MeasurableSet[H.prod C] S)
    (hae : ∀ᵐ ω ∂P, (ω, ω) ∈ S) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂P, (ω, ω') ∈ S := by
  let _ : MeasurableSpace Ω := mΩ
  have hindic : Measurable[H.prod C] (Sᶜ.indicator (1 : Ω × Ω → ℝ≥0∞)) := by
    let _ : MeasurableSpace (Ω × Ω) := H.prod C
    exact measurable_one.indicator hS.compl
  have hadd := lintegral_diagonal hH hC hind hindic
  have hz : (∫⁻ ω, Sᶜ.indicator (1 : Ω × Ω → ℝ≥0∞) (ω, ω) ∂P) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae] with ω hω
    exact Set.indicator_of_notMem (by simpa only [Set.mem_compl_iff, not_not] using hω) _
  have hm : @Measurable (Ω × Ω) ℝ≥0∞ (mΩ.prod mΩ) _ (Sᶜ.indicator 1) :=
    hindic.comp ((measurable_id'' hH).comp (@measurable_fst Ω Ω mΩ mΩ) |>.prodMk
      ((measurable_id'' hC).comp (@measurable_snd Ω Ω mΩ mΩ)))
  have hzero := (lintegral_eq_zero_iff hm.lintegral_prod_right').1 (hadd.symm.trans hz)
  filter_upwards [hzero] with ω hω
  have hh := (lintegral_eq_zero_iff (hm.comp measurable_prodMk_left)).1 hω
  filter_upwards [hh] with ω' hω'
  by_contra hbad
  simp [Set.indicator_of_mem (show (ω, ω') ∈ Sᶜ from hbad) _] at hω'

end KPZ.Removal
