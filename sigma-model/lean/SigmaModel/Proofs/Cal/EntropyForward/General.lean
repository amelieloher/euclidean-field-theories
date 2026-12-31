module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.Order.Chebyshev

/-!
# General facts used for `CalEntropyForward`, P2:L4780–4793

Two rearrangements of composition-products, the total variation distance of two images of one
measure, and the Cauchy–Schwarz inequality for a finite family of functions on a probability
space.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyForward

/-- A kernel which reads its input through `f` can be pushed forward along `f`. -/
theorem map_compProd_comap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (m : Measure A) [SFinite m] (ρ : Kernel B C) [IsSFiniteKernel ρ]
    (f : A → B) (hf : Measurable f) :
    (m ⊗ₘ ρ.comap f hf).map (Prod.map f id) = m.map f ⊗ₘ ρ := by
  ext t ht
  rw [Measure.map_apply (hf.prodMap measurable_id) ht,
    Measure.compProd_apply ((hf.prodMap measurable_id) ht), Measure.compProd_apply ht,
    lintegral_map (Kernel.measurable_kernel_prodMk_left ht) hf]
  rfl

/-- Forgetting the intermediate variable of two successive draws. -/
theorem map_compProd_compProd {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (m : Measure A) [SFinite m] (κ : Kernel A B) [IsSFiniteKernel κ]
    (ρ : Kernel (A × B) C) [IsSFiniteKernel ρ] :
    ((m ⊗ₘ κ) ⊗ₘ ρ).map (fun q => (q.1.1, q.2)) = m ⊗ₘ (κ ⊗ₖ ρ).snd := by
  have hg : Measurable (fun q : (A × B) × C => (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  ext t ht
  rw [Measure.map_apply hg ht, Measure.compProd_apply (hg ht),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hg ht)),
    Measure.compProd_apply ht]
  refine lintegral_congr fun a => ?_
  rw [Kernel.snd_apply' _ _ (measurable_prodMk_left ht),
    Kernel.compProd_apply (measurable_snd (measurable_prodMk_left ht))]
  rfl

/-- The distance of two images of one measure is at most the mass on which the maps differ. -/
theorem tv_map_le_disagreement {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    (γ : Measure W) {u v : W → X} (hu : Measurable u) (hv : Measurable v) :
    Bg.tv (γ.map u) (γ.map v) ≤ γ {w | u w ≠ v w} := by
  refine Bg.TotalVariation.le_iff_event.mpr fun t ht => ?_
  rw [Measure.map_apply hu ht, Measure.map_apply hv ht]
  constructor
  · refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
    by_cases h : u w = v w
    · exact Or.inl (show v w ∈ t from h ▸ hw)
    · exact Or.inr h
  · refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
    by_cases h : u w = v w
    · exact Or.inl (show u w ∈ t from h.symm ▸ hw)
    · exact Or.inr h

/-- The total variation distance of two probability laws is at most one. -/
theorem tv_prob_le_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Bg.tv μ ν ≤ 1 :=
  Bg.TotalVariation.le_iff_event.mpr fun _ _ =>
    ⟨prob_le_one.trans le_add_self, prob_le_one.trans le_add_self⟩

/-- Cauchy–Schwarz for a finite family on a probability space: the sum of the means is bounded
by the root of the number of functions times the total second moment. -/
theorem sum_toReal_lintegral_le_sqrt {V ι : Type*} [MeasurableSpace V] [Fintype ι]
    (m : Measure V) [IsProbabilityMeasure m] (d : ι → V → ℝ≥0∞) (hd : ∀ i, Measurable (d i))
    (hd1 : ∀ i v, d i v ≤ 1) {S : ℝ} (hS : 0 ≤ S)
    (hsq : ∑ i, ∫⁻ v, d i v ^ 2 ∂m ≤ ENNReal.ofReal S) :
    ∑ i, (∫⁻ v, d i v ∂m).toReal ≤ Real.sqrt (Fintype.card ι * S) := by
  have hfin (i : ι) : ∫⁻ v, d i v ^ 2 ∂m ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun i => ∫⁻ v, d i v ^ 2 ∂m) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans hsq)
  have hone (i : ι) : (∫⁻ v, d i v ∂m).toReal ^ 2 ≤ (∫⁻ v, d i v ^ 2 ∂m).toReal := by
    have htop (v : V) : d i v < ∞ := (hd1 i v).trans_lt ENNReal.one_lt_top
    set f : V → ℝ := fun v => (d i v).toReal with hf
    have hfm : Measurable f := (hd i).ennreal_toReal
    have hf2 : MemLp f 2 m :=
      MemLp.of_bound hfm.aestronglyMeasurable 1 (.of_forall fun v => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hd1 i v))
    have h1 : ∫ v, f v ∂m = (∫⁻ v, d i v ∂m).toReal :=
      integral_toReal (hd i).aemeasurable (.of_forall htop)
    have h2 : ∫ v, f v ^ 2 ∂m = (∫⁻ v, d i v ^ 2 ∂m).toReal := by
      rw [← integral_toReal ((hd i).pow_const 2).aemeasurable
        (.of_forall fun v => ENNReal.pow_lt_top (htop v))]
      simp [hf, ENNReal.toReal_pow]
    have h := variance_nonneg f m
    rw [variance_eq_sub hf2] at h
    simp only [Pi.pow_apply] at h
    rw [h1, h2] at h
    linarith
  have htot : ∑ i, (∫⁻ v, d i v ∂m).toReal ^ 2 ≤ S := by
    refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
    rw [← ENNReal.toReal_sum fun i _ => hfin i]
    exact ENNReal.toReal_le_of_le_ofReal hS hsq
  refine Real.le_sqrt_of_sq_le ?_
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_univ]
  exact mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _)

end SigmaModel.CalEntropyForward
