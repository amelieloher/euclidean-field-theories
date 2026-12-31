module

public import SigmaModel.Statements.Entropy.TotalVariation
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import SigmaModel.Proofs.Entropy.Windows.TV

/-!
# Total variation facts for the entropy transfer
Used for `CalEntropyTransfer` and `CalEntropyChordTransfer`, P2:L4795–4813: the coupling bound,
mixtures over a common input law, and the passage of a window through a local Markov kernel.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyTransfer

variable {Ω W X Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace U]

/-- The total variation distance of two probability laws is at most one. -/
theorem tv_le_one_of_prob (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Bg.tv μ ν ≤ 1 :=
  Bg.TotalVariation.le_iff_event.mpr fun _ _ =>
    ⟨prob_le_one.trans le_add_self, prob_le_one.trans le_add_self⟩

theorem tv_ne_top (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Bg.tv μ ν ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (tv_le_one_of_prob μ ν)

/-- The distance of two images of one law is at most the mass on which the maps differ. -/
theorem tv_map_le_ne (γ : Measure Ω) {u v : Ω → X} (hu : Measurable u) (hv : Measurable v) :
    Bg.tv (γ.map u) (γ.map v) ≤ γ {w | u w ≠ v w} := by
  refine Bg.TotalVariation.le_iff_event.mpr fun t ht => ?_
  rw [Measure.map_apply hu ht, Measure.map_apply hv ht]
  have key : ∀ a b : Ω → X, {w | a w ≠ b w} = {w | u w ≠ v w} →
      γ (a ⁻¹' t) ≤ γ (b ⁻¹' t) + γ {w | u w ≠ v w} := by
    intro a b hab
    rw [← hab]
    refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
    by_cases h : a w = b w
    · exact Or.inl (show b w ∈ t from h ▸ hw)
    · exact Or.inr h
  refine ⟨key u v rfl, key v u ?_⟩
  ext w
  exact ne_comm

/-- A Markov kernel does not increase the distance. -/
theorem tv_bind_le (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel W X) [IsMarkovKernel κ] : Bg.tv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ Bg.tv μ ν :=
  (EntropyMixtureTV.proof W X μ ν κ κ).2

/-- Two extensions of one law differ by at most the mean distance of the kernels. -/
theorem tv_compProd_le (μ : Measure W) [IsProbabilityMeasure μ]
    (κ η : Kernel W X) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Bg.tv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ ∫⁻ w, Bg.tv (κ w) (η w) ∂μ := by
  rw [Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod]
  refine (EntropyMixtureTV.proof W (W × X) μ μ _ _).1.trans (lintegral_mono fun w => ?_)
  have h : ∀ ζ : Kernel W X, [IsMarkovKernel ζ] →
      (Kernel.id ×ₖ ζ) w = (ζ w).map (Prod.mk w) := by
    intro ζ _
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
  rw [h κ, h η]
  exact Bg.TotalVariation.map _ _ measurable_prodMk_left

/-- The law obtained by keeping the first coordinate and passing the second through `κ`. -/
@[expose] noncomputable def lift (κ : Kernel U X) : Kernel (Y × U) (Y × X) :=
  Kernel.deterministic Prod.fst measurable_fst ×ₖ κ.comap Prod.snd measurable_snd

instance (κ : Kernel U X) [IsMarkovKernel κ] : IsMarkovKernel (lift (Y := Y) κ) := by
  unfold lift
  infer_instance

theorem lift_apply (κ : Kernel U X) [IsSFiniteKernel κ] (p : Y × U) :
    lift κ p = (κ p.2).map (Prod.mk p.1) := by
  unfold lift
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_prod]

/-- Passing the second coordinate of a law through `κ`, read on the underlying variable. -/
theorem lift_bind (T : Measure W) [IsProbabilityMeasure T] (κ : Kernel U X) [IsMarkovKernel κ]
    {k : W → Y} {u : W → U} (hk : Measurable k) (hu : Measurable u) :
    lift κ ∘ₘ T.map (fun w => (k w, u w)) =
      (T ⊗ₘ κ.comap u hu).map (fun p => (k p.1, p.2)) := by
  have hF : Measurable (fun p : W × X => (k p.1, p.2)) :=
    (hk.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind (lift κ).aemeasurable hg.aemeasurable,
    lintegral_map hg.lintegral_kernel (hk.prodMk hu), lintegral_map hg hF,
    Measure.lintegral_compProd (show Measurable (fun p : W × X => g (k p.1, p.2)) from hg.comp hF)]
  refine lintegral_congr fun w => ?_
  rw [lift_apply, lintegral_map hg measurable_prodMk_left, Kernel.comap_apply]

/-- The triangle inequality in real numbers, with a bound for the second side. -/
theorem toReal_tv_le_add (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : ℝ≥0∞} (h : Bg.tv ν ρ ≤ d) (hd : d ≠ ∞) :
    (Bg.tv μ ρ).toReal ≤ (Bg.tv μ ν).toReal + d.toReal := by
  have h1 := tv_ne_top μ ν
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, hd⟩)
    ((Bg.TotalVariation.triangle μ ν ρ).trans (add_le_add le_rfl h))).trans_eq
    (ENNReal.toReal_add h1 hd)

theorem isProbabilityMeasure_map' (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → X}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

/-- A window read through a local kernel: the distance of the outputs is bounded by the distance
of the two restored laws and the two errors of the local description, P2:L4795–4801. -/
theorem tv_triangle_lift {T S : Measure Ω} [IsProbabilityMeasure T] [IsProbabilityMeasure S]
    (κ : Kernel U X) [IsMarkovKernel κ] {input : Ω → Y × U} {output : Ω → Y × X}
    (hi : Measurable input) (ho : Measurable output) :
    (Bg.tv (T.map output) (S.map output)).toReal ≤
      (Bg.tv (lift κ ∘ₘ T.map input) (lift κ ∘ₘ S.map input)).toReal +
        (Bg.tv (T.map output) (lift κ ∘ₘ T.map input)).toReal +
        (Bg.tv (S.map output) (lift κ ∘ₘ S.map input)).toReal := by
  have := isProbabilityMeasure_map' T hi
  have := isProbabilityMeasure_map' S hi
  have := isProbabilityMeasure_map' T ho
  have := isProbabilityMeasure_map' S ho
  have h : Bg.tv (T.map output) (S.map output) ≤
      Bg.tv (T.map output) (lift κ ∘ₘ T.map input) +
        (Bg.tv (lift κ ∘ₘ T.map input) (lift κ ∘ₘ S.map input) +
          Bg.tv (S.map output) (lift κ ∘ₘ S.map input)) := by
    refine (Bg.TotalVariation.triangle _ (lift κ ∘ₘ T.map input) _).trans
      (add_le_add le_rfl ?_)
    refine (Bg.TotalVariation.triangle _ (lift κ ∘ₘ S.map input) _).trans
      (add_le_add le_rfl ?_)
    rw [Bg.TotalVariation.symm]
  have h1 := tv_ne_top (T.map output) (lift κ ∘ₘ T.map input)
  have h2 := tv_ne_top (lift κ ∘ₘ T.map input) (lift κ ∘ₘ S.map input)
  have h3 := tv_ne_top (S.map output) (lift κ ∘ₘ S.map input)
  have h4 := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add h1 (by finiteness), ENNReal.toReal_add h2 h3] at h4
  linarith

end SigmaModel.CalEntropyTransfer
