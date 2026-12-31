module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Proofs.Hist.InverseEnergy.Measure
public import SigmaModel.Proofs.Hist.InverseEnergy.BoundedTests
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The removal cost increases when the spatial rate decreases
P2:L3506–3514, L3685. For bounded measurable tests the history integrals exist, so the pointwise
comparison of the weights can be integrated.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Grad Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {h : StepData X Y (Site R R) J n}

section Weights
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R]

/-- The weight of a member in `historyRemoval`. -/
@[expose] noncomputable def Gap.removalWeight (h : StepData X Y (Site R R) J n) (u : ℝ)
    (o : Option (Site R R)) : h.Word → ℝ := match o with
  | none => fun _ => 1
  | some x => spatialWeight h x u

theorem Gap.removalWeight_bounds {u : ℝ} (hu : 0 ≤ u) (o : Option (Site R R)) (g : h.Word) :
    0 ≤ removalWeight h u o g ∧ removalWeight h u o g ≤ 1 := by
  cases o with
  | none => exact ⟨zero_le_one,le_rfl⟩
  | some x =>
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Nat.cast_nonneg _))⟩

theorem Gap.removalWeight_anti {u u' : ℝ} (hu : u ≤ u') (o : Option (Site R R)) (g : h.Word) :
    removalWeight h u' o g ≤ removalWeight h u o g := by
  cases o with
  | none => exact le_rfl
  | some x =>
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (Nat.cast_nonneg _))

theorem Gap.removalWeight_measurable (u : ℝ) (o : Option (Site R R)) :
    Measurable (removalWeight h u o) := by
  cases o with
  | none => exact measurable_const
  | some x => exact HistoryInverseEnergy.measurable_shape_fun (fun s =>
      Real.exp (-u * (s.1.biUnion fun j => (h.rules j).patch).sup (siteDist x)))

end Weights

/-- The integrand of `historyRemoval`. -/
@[expose] noncomputable def Gap.removalTerm (h : StepData X Y (Site R R) J n) (u : ℝ)
    (o : Option (Site R R)) (f : Config X n → ℂ) (z : State X Y n × h.Collection) : ℝ :=
  ∑ j : J, Sum.elim (fun _ => 0) (removalWeight h u o) (z.2 j) *
    ‖historyTest h f z.1 z.2 - historyTest h f z.1 (Collection.erase z.2 j)‖^2

theorem Gap.historyRemoval_eq (u : ℝ) (o : Option (Site R R)) (f : Config X n → ℂ)
    (r : State X Y n) :
    historyRemoval h u o f r = ∫ γ, removalTerm h u o f (r,γ) ∂h.π ∅ r := by
  classical
  unfold historyRemoval StepData.form
  refine integral_congr_ae (.of_forall fun γ => ?_)
  unfold removalTerm members
  dsimp only
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hj : γ j with a | g
  · simp
  · cases o <;> simp [removalWeight]

theorem Gap.removalTerm_nonneg {u : ℝ} (hu : 0 ≤ u) (o : Option (Site R R)) (f : Config X n → ℂ)
    (z : State X Y n × h.Collection) : 0 ≤ removalTerm h u o f z := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
  rcases z.2 j with a | g
  · exact le_rfl
  · exact (removalWeight_bounds hu o g).1

theorem Gap.removalTerm_anti {u u' : ℝ} (hu : u ≤ u') (o : Option (Site R R)) (f : Config X n → ℂ)
    (z : State X Y n × h.Collection) : removalTerm h u' o f z ≤ removalTerm h u o f z := by
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rcases z.2 j with a | g
  · exact le_rfl
  · exact removalWeight_anti hu o g

theorem Gap.removalTerm_bounded {u : ℝ} (hu : 0 ≤ u) (o : Option (Site R R)) {f : Config X n → ℂ}
    (hundo : Measurable (Function.uncurry (h.weights ∅).undo)) (hf : Measurable f) {C : ℝ}
    (hC : ∀ q, ‖f q‖ ≤ C) : HistoryInverseEnergy.BoundedMeasurable (removalTerm h u o f) := by
  have hF : Measurable (fun z : State X Y n × h.Collection => historyTest h f z.1 z.2) :=
    hf.comp hundo
  constructor
  · refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
    · exact (measurable_const.sumElim (removalWeight_measurable u o)).comp
        ((measurable_pi_apply j).comp measurable_snd)
    · refine ((hF.sub (hF.comp (measurable_fst.prodMk
        ((HistoryInverseEnergy.measurable_erase j).comp measurable_snd)))).norm).pow_const 2
  · refine ⟨∑ _j : J, 1*(C+C)^2,fun z => ?_⟩
    rw [Real.norm_of_nonneg (removalTerm_nonneg hu o f z)]
    refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ ?_ (sq_nonneg _) zero_le_one
    · rcases z.2 j with a | g
      · exact zero_le_one
      · exact (removalWeight_bounds hu o g).2
    · exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) 2

/-- The mean over the retained joint law. -/
theorem Gap.integral_joint {A Γ Z : Type*} [MeasurableSpace A] [MeasurableSpace Γ]
    (w : HistoryWeights A Γ Z) (r : A) {T : A × Γ → ℝ} (hT : Measurable T) :
    ∫ z, T z ∂w.joint r = ∫ γ, T (r,γ) ∂w.law r :=
  integral_map measurable_prodMk_left.aemeasurable hT.aestronglyMeasurable

/-- An integral over a mixture. -/
theorem Gap.integral_bind {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure A} {κ : A → Measure B} (hκ : Measurable κ)
    {F : B → E} (hF : Integrable F (μ.bind κ)) : ∫ z, F z ∂μ.bind κ = ∫ q, ∫ z, F z ∂κ q ∂μ :=
  Kernel.integral_comp (κ := Kernel.const Unit μ) (η := ⟨κ,hκ⟩) (a := ()) hF

/-- For bounded measurable tests the removal integrand is measurable, bounded on the chart and
decreasing in the spatial rate. -/
theorem Gap.historyRemoval_facts (hfin : IsFiniteMeasure (h.weights ∅).reference)
    (hw : Measurable (Function.uncurry (h.weights ∅).weight))
    (hundo : Measurable (Function.uncurry (h.weights ∅).undo)) {f : Config X n → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) (o : Option (Site R R)) {u u' : ℝ}
    (hu : 0 ≤ u) (huu : u ≤ u') :
    Measurable (historyRemoval h u o f) ∧ ∃ B, ∀ r, IsProbabilityMeasure (h.π ∅ r) →
      0 ≤ historyRemoval h u' o f r ∧ historyRemoval h u' o f r ≤ historyRemoval h u o f r ∧
      historyRemoval h u o f r ≤ B := by
  have hb := removalTerm_bounded hu o hundo hf hC
  have hb' := removalTerm_bounded (hu.trans huu) o hundo hf hC
  obtain ⟨B,hB⟩ := hb.bound
  constructor
  · have he : historyRemoval h u o f =
        fun r => ∫ z, removalTerm h u o f z ∂(h.weights ∅).joint r := by
      funext r
      rw [historyRemoval_eq,integral_joint _ _ hb.measurable]
      rfl
    rw [he]
    have hκ := HistoryObservationKernel.measurable_joint (h.weights ∅) hw
    exact (hb.measurable.stronglyMeasurable.integral_kernel (κ := ⟨_,hκ⟩)).measurable
  · refine ⟨B,fun r hr => ?_⟩
    have hm : ∀ {T : State X Y n × h.Collection → ℝ},
        HistoryInverseEnergy.BoundedMeasurable T → Integrable (fun γ => T (r,γ)) (h.π ∅ r) :=
      fun hT => (hT.comp measurable_prodMk_left).integrable _
    simp only [historyRemoval_eq]
    refine ⟨integral_nonneg fun γ => removalTerm_nonneg (hu.trans huu) o f _,
      integral_mono (hm hb') (hm hb) fun γ => removalTerm_anti huu o f _,?_⟩
    refine (integral_mono (hm hb) (integrable_const B) fun γ =>
      (Real.le_norm_self _).trans (hB _)).trans_eq ?_
    simp

end SigmaModel
