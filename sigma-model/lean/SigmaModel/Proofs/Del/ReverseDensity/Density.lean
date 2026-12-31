module

public import SigmaModel.Statements.Del.ReverseDensity
import SigmaModel.Proofs.Compact.Laws.WeightSupport
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The joint density of residual spins and histories, for u.del.reverseDensity
`DelJointDraw` has an explicit density relative to product area times the history
reference (P2:L3776–3790, e.hist.law and e.hist.integral).
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelReverseDensity

theorem measurable_withDensity_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] {k : α → β → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) :
    Measurable (fun a => (ν.withDensity (k a)).map (fun b => (a, b))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hval : (fun a => (ν.withDensity (k a)).map (fun b => (a, b)) s) =
      fun a => ∫⁻ b, s.indicator (fun z => k z.1 z.2) (a, b) ∂ν := by
    funext a
    rw [Measure.map_apply measurable_prodMk_left hs,
      withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs)]
    rfl
  rw [hval]
  exact Measurable.lintegral_prod_right' (ν := ν) (Measurable.indicator hk hs)

/-- A density in the base point followed by a density on the fibre is a density on
the product. -/
theorem bind_withDensity_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] {f : α → ℝ≥0∞} (hf : Measurable f)
    {k : α → β → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) :
    (μ.withDensity f).bind (fun a => (ν.withDensity (k a)).map (fun b => (a, b))) =
      (μ.prod ν).withDensity (fun z => f z.1 * k z.1 z.2) := by
  have hka : ∀ a, Measurable (k a) := fun a => hk.comp measurable_prodMk_left
  have hval : ∀ (s : Set (α × β)), MeasurableSet s → ∀ a,
      (ν.withDensity (k a)).map (fun b => (a, b)) s =
        ∫⁻ b, s.indicator (fun z => k z.1 z.2) (a, b) ∂ν := by
    intro s hs a
    rw [Measure.map_apply measurable_prodMk_left hs,
      withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs)]
    rfl
  have hm : ∀ (s : Set (α × β)), MeasurableSet s →
      Measurable (fun a => ∫⁻ b, s.indicator (fun z => k z.1 z.2) (a, b) ∂ν) :=
    fun s hs => Measurable.lintegral_prod_right' (ν := ν) (Measurable.indicator hk hs)
  have hmeas := measurable_withDensity_map ν hk
  ext s hs
  have hfk : Measurable (fun z : α × β => f z.1 * k z.1 z.2) := (hf.comp measurable_fst).mul hk
  rw [Measure.bind_apply hs hmeas.aemeasurable]
  simp_rw [hval s hs]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf (hm s hs), withDensity_apply _ hs,
    ← lintegral_indicator hs,
    lintegral_prod _ ((hfk.indicator hs).aemeasurable)]
  refine lintegral_congr fun a => ?_
  rw [Pi.mul_apply, ← lintegral_const_mul (f a) (f := fun b => s.indicator
    (fun z => k z.1 z.2) (a, b)) ((Measurable.indicator hk hs).comp measurable_prodMk_left)]
  refine lintegral_congr fun b => ?_
  by_cases h : (a, b) ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

/-- Change of variables for a density under a measure-preserving equivalence. -/
theorem map_withDensity_preserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = μ.withDensity (fun z => f (e.symm z)) := by
  ext s hs
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  have h := he.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun z => f (e.symm z)) s
  simpa only [e.symm_apply_apply] using h

theorem measurable_xi {t : Tests} (ht : t.Valid) : Measurable t.ξ := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -⟩ := ht
  set S : Set ℝ := {r | r ^ 2 / 2 < 2 * t.σ ^ 2} with hS
  have hSm : MeasurableSet S :=
    (isOpen_lt ((continuous_pow 2).div_const 2) continuous_const).measurableSet
  have hc : ContinuousOn (fun r : ℝ => Real.exp (-t.wall (r ^ 2 / 2))) S :=
    Real.continuous_exp.comp_continuousOn
      ((hw.continuousOn.comp ((continuous_pow 2).div_const 2).continuousOn fun r hr => hr).neg)
  have h : t.ξ = S.piecewise (fun r => Real.exp (-t.wall (r ^ 2 / 2))) (fun _ => 0) := by
    funext r
    unfold Tests.ξ Set.piecewise
    rfl
  rw [h]
  exact hc.measurable_piecewise continuousOn_const hSm

variable {g : Grid}

theorem probability_productUnif (X : Type*) [Fintype X] :
    IsProbabilityMeasure (productUnif X 3) := by
  have : IsProbabilityMeasure (sphUnif 3) := isProbabilityMeasure_sphUnif (by norm_num)
  unfold productUnif
  infer_instance

theorem measurable_residualChord (S : Config g.X 3) (x : g.X) :
    Measurable (fun q : Config g.X 3 => residualChord q S x) := by
  unfold residualChord
  exact ((measurable_subtype_coe.comp (measurable_pi_apply x)).sub measurable_const).norm

theorem measurable_Wzero (φ : ℝ → ℝ) (V : Config g.Y 3) :
    Measurable (fun q : Config g.X 3 => g.Wzero φ q V) := by
  unfold Grid.Wzero Grid.noiseChord hat
  refine Finset.measurable_sum _ fun Y _ => ?_
  have hm : Measurable (fun q : Config g.X 3 => g.mean φ q Y) := by
    unfold Grid.mean
    refine Finset.measurable_sum _ fun x _ => ?_
    have h : Measurable (fun q : Config g.X 3 => (q x : Amb 3)) :=
      measurable_subtype_coe.comp (measurable_pi_apply x)
    exact h.const_smul (g.Q φ Y x)
  exact ((measurable_const.sub (hm.norm.inv.smul hm)).norm.pow_const 2).div_const 2

theorem measurable_Dres {t : Tests} (S : Config g.X 3) :
    Measurable (fun q : Config g.X 3 => t.Dres q S) := by
  unfold Tests.Dres Tests.B
  refine Measurable.const_mul (Finset.measurable_sum _ fun x _ => ?_) _
  exact (CompactLaws.continuous_penalty t.penProfile _).measurable.comp
    (measurable_residualChord S x)

variable [LinearOrder g.TestLabel]

/-- The density of the joint draw relative to product area and the history reference. -/
@[expose] noncomputable def jointDensity (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3)
    (z : Config g.X 3 × p.Collection) : ℝ≥0∞ := by
  classical
  exact if z.1 ∈ chart D.tests.τ then
    ENNReal.ofReal (g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z z.1 V /
      g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) *
    ENNReal.ofReal (p.weight ∅ (z.1, V) z.2 / p.Z ∅ (z.1, V))
  else 0

theorem measurable_weightRatio (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3)
    (hfin : IsFiniteMeasure (p.weights ∅).reference)
    (hw : Measurable (Function.uncurry (p.weights ∅).weight)) :
    Measurable (Function.uncurry (fun (q : Config g.X 3) (γ : p.Collection) =>
      ENNReal.ofReal (p.weight ∅ (q, V) γ / p.Z ∅ (q, V)))) := by
  have hZp : Measurable (p.Z ∅) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := (p.weights ∅).reference)).measurable
  have h1 : Measurable (fun z : Config g.X 3 × p.Collection => p.weight ∅ (z.1, V) z.2) :=
    hw.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  exact (h1.div (hZp.comp (measurable_fst.prodMk measurable_const))).ennreal_ofReal

theorem measurable_jointDensity (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3) (ht : D.tests.Valid)
    (hU : ContinuousOn D.incoming.U (chart D.tests.τ)) (hZm : Measurable D.Z)
    (hfin : IsFiniteMeasure (p.weights ∅).reference)
    (hw : Measurable (Function.uncurry (p.weights ∅).weight)) :
    Measurable (jointDensity D p V) := by
  classical
  have hch : MeasurableSet (chart D.tests.τ : Set (Config g.X 3)) :=
    (CompactLaws.isOpen_chart _).measurableSet
  set Ut : Config g.X 3 → ℝ := (chart D.tests.τ).piecewise D.incoming.U (fun _ => 0) with hUt
  have hUm : Measurable Ut := hU.measurable_piecewise continuousOn_const hch
  have hreg : Measurable (fun q => g.regularIntegrand D.φ D.tests D.b Ut D.centres D.Z q V) := by
    unfold Grid.regularIntegrand
    refine ((((hUm.add (measurable_Wzero _ _)).add (measurable_Dres _)).const_mul
      _).exp.mul (hZm.comp (measurable_id.prodMk measurable_const))).mul
      (Finset.measurable_prod _ fun x _ => ?_)
    exact (measurable_xi ht).comp (measurable_residualChord _ x)
  have hk := measurable_weightRatio p V hfin hw
  have heq : jointDensity D p V = fun z => if z.1 ∈ chart D.tests.τ then
      ENNReal.ofReal (g.regularIntegrand D.φ D.tests D.b Ut D.centres D.Z z.1 V /
        g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) *
      ENNReal.ofReal (p.weight ∅ (z.1, V) z.2 / p.Z ∅ (z.1, V))
      else 0 := by
    funext z
    unfold jointDensity
    by_cases hz : z.1 ∈ chart D.tests.τ
    · have h : Ut z.1 = D.incoming.U z.1 := by rw [hUt, Set.piecewise_eq_of_mem _ _ _ hz]
      rw [ite_eq_left hz, ite_eq_left hz]
      simp only [Grid.regularIntegrand, h]
    · rw [ite_eq_right hz, ite_eq_right hz]
  rw [heq]
  refine Measurable.ite (measurable_fst hch) ?_ measurable_const
  exact ((hreg.comp measurable_fst).div_const _).ennreal_ofReal.mul hk

theorem jointDraw_eq (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (V : Config g.Y 3) (ht : D.tests.Valid)
    (hU : ContinuousOn D.incoming.U (chart D.tests.τ)) (hZm : Measurable D.Z)
    (hfin : IsFiniteMeasure (p.weights ∅).reference)
    (hw : Measurable (Function.uncurry (p.weights ∅).weight)) :
    DelJointDraw D p V =
      ((productUnif g.X 3).prod (p.weights ∅).reference).withDensity (jointDensity D p V) := by
  classical
  have := probability_productUnif g.X
  have hch : MeasurableSet (chart D.tests.τ : Set (Config g.X 3)) :=
    (CompactLaws.isOpen_chart _).measurableSet
  set Ut : Config g.X 3 → ℝ := (chart D.tests.τ).piecewise D.incoming.U (fun _ => 0) with hUt
  have hUm : Measurable Ut := hU.measurable_piecewise continuousOn_const hch
  set f : Config g.X 3 → ℝ≥0∞ := fun q => ENNReal.ofReal
    (g.regularIntegrand D.φ D.tests D.b Ut D.centres D.Z q V /
      g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) with hf
  have hfm : Measurable f := by
    refine (Measurable.div_const ?_ _).ennreal_ofReal
    unfold Grid.regularIntegrand
    refine ((((hUm.add (measurable_Wzero _ _)).add (measurable_Dres _)).const_mul
      _).exp.mul (hZm.comp (measurable_id.prodMk measurable_const))).mul
      (Finset.measurable_prod _ fun x _ => ?_)
    exact (measurable_xi ht).comp (measurable_residualChord _ x)
  have hfeq : ∀ q ∈ chart D.tests.τ, f q = ENNReal.ofReal
      (g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V /
        g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) := by
    intro q hq
    have h : Ut q = D.incoming.U q := by rw [hUt, Set.piecewise_eq_of_mem _ _ _ hq]
    simp only [hf, Grid.regularIntegrand, h]
  have hres : compactResidual D V =
      ((productUnif g.X 3).restrict (chart D.tests.τ)).withDensity f := by
    unfold compactResidual Grid.conditionalFine
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hch] with q hq using (hfeq q hq).symm
  set k : Config g.X 3 → p.Collection → ℝ≥0∞ := fun q γ =>
    ENNReal.ofReal (p.weight ∅ (q, V) γ / p.Z ∅ (q, V)) with hk
  have hkm : Measurable (Function.uncurry k) := measurable_weightRatio p V hfin hw
  have hπ : ∀ q : Config g.X 3, p.π ∅ (q, V) = (p.weights ∅).reference.withDensity (k q) :=
    fun q => rfl
  unfold DelJointDraw
  simp_rw [hπ]
  rw [hres, bind_withDensity_map _ _ hfm hkm, ← Measure.restrict_univ
    (μ := (p.weights ∅).reference), Measure.prod_restrict, Measure.restrict_univ,
    ← withDensity_indicator (hch.prod MeasurableSet.univ)]
  congr 1
  funext z
  unfold jointDensity
  by_cases hz : z.1 ∈ chart D.tests.τ
  · rw [Set.indicator_of_mem (Set.mk_mem_prod hz (Set.mem_univ z.2)), ite_eq_left hz, hfeq _ hz]
  · rw [Set.indicator_of_notMem (fun h => hz h.1), ite_eq_right hz]

end SigmaModel.DelReverseDensity
