module

public import SigmaModel.Proofs.Grad.HistoryCoupling.Undo
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Inverse
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The cost of undoing the history in the mean of one spin, P2:L5000–5009
A spin of the fine field moves under the reverse history only on the event that a word covers
its block, so the mean after undoing differs from the mean before by twice the history moment.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalMeanStep

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The undone mean of one fine spin, at one supported input. -/
theorem undo_mean_fibre (hN : HistoryNormalisation.Stmt) (hn : 3 ≤ n) (hR : 3 ≤ R)
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    (r : State X Y n) (hr : r ∈ d.chart) (x : X) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : d.moment ∅ r (d.block x) 1 ≤ ε) :
    IsProbabilityMeasure ((d.weights ∅).joint r) ∧
      ‖(∫ z, (((d.weights ∅).undo z.1 z.2) x : Amb n) ∂(d.weights ∅).joint r) -
        (r.1 x : Amb n)‖ ≤ 2*ε := by
  have hnormal := hN n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2
    R hR X Y J d hd hsm ∅ MeasurableSet.empty
  obtain ⟨hfin, -, hw, hu, -, hfib⟩ := hnormal
  obtain ⟨-, -, hπ, hae⟩ := hfib r hr
  have hmeas : Measurable fun γ : d.Collection => (r, γ) := measurable_prodMk_left
  have hlaw : (d.weights ∅).law r = d.π ∅ r := rfl
  have hjoint : (d.weights ∅).joint r = (d.π ∅ r).map fun γ => (r, γ) := rfl
  refine ⟨by rw [hjoint]; exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 hπ,
    ?_⟩
  have hf : Measurable fun z : State X Y n × d.Collection =>
      (((d.weights ∅).undo z.1 z.2) x : Amb n) :=
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp hu)
  have hf' : Measurable fun γ : d.Collection => ((Collection.undo γ r).1 x : Amb n) :=
    hf.comp hmeas
  rw [hjoint, integral_map hmeas.aemeasurable hf.aestronglyMeasurable]
  change ‖(∫ γ, ((Collection.undo γ r).1 x : Amb n) ∂d.π ∅ r) - (r.1 x : Amb n)‖ ≤ _
  have hnorm (v : Sph n) : ‖(v : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hi : Integrable (fun γ : d.Collection => ((Collection.undo γ r).1 x : Amb n))
      (d.π ∅ r) :=
    Integrable.of_bound hf'.aestronglyMeasurable 1 (ae_of_all _ fun γ => (hnorm _).le)
  have h1 : (∫ γ, ((Collection.undo γ r).1 x : Amb n) ∂d.π ∅ r) - (r.1 x : Amb n) =
      ∫ γ, (((Collection.undo γ r).1 x : Amb n) - (r.1 x : Amb n)) ∂d.π ∅ r := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [h1]
  set S : Set d.Collection := {γ | (Collection.undo γ r).1 x ≠ r.1 x} with hS
  have hSm : MeasurableSet S := by
    have h : S = (fun γ : d.Collection => ((Collection.undo γ r).1 x : Amb n)) ⁻¹'
        {(r.1 x : Amb n)}ᶜ := by
      ext γ
      simp only [hS, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff, ne_eq]
      rw [Subtype.coe_inj]
    rw [h]
    exact hf' (measurableSet_singleton _).compl
  have hmove := GradHistoryCoupling.measure_moved_le hd r hae x
  have hSle : (d.π ∅ r).real S ≤ ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε (hmove.trans (ENNReal.ofReal_le_ofReal hm))
  have hbound : ∀ γ : d.Collection,
      ‖((Collection.undo γ r).1 x : Amb n) - (r.1 x : Amb n)‖ ≤
        S.indicator (fun _ => (2 : ℝ)) γ := by
    intro γ
    by_cases h : γ ∈ S
    · rw [Set.indicator_of_mem h]
      refine (norm_sub_le _ _).trans ?_
      rw [hnorm, hnorm]
      norm_num
    · rw [Set.indicator_of_notMem h]
      have h' : (Collection.undo γ r).1 x = r.1 x := not_not.mp h
      rw [h', sub_self, norm_zero]
  refine (norm_integral_le_of_norm_le ((integrable_const (2 : ℝ)).indicator hSm)
    (ae_of_all _ hbound)).trans ?_
  rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hSle two_pos.le

/-- The mean of one fine spin after the reverse step differs from its mean under the residual
law by at most twice the history moment. -/
theorem undo_mean_le (hN : HistoryNormalisation.Stmt) (hn : 3 ≤ n) (hR : 3 ≤ R)
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    (V : Config Y n) (ν : Measure (Config X n)) [IsProbabilityMeasure ν]
    {A : Set (Config X n)} (hA : MeasurableSet A) (hνA : ∀ᵐ q ∂ν, q ∈ A)
    (hchart : ∀ q ∈ A, (q, V) ∈ d.chart) (x : X) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ q ∈ A, d.moment ∅ (q, V) (d.block x) 1 ≤ ε) :
    ‖(∫ q', (q' x : Amb n) ∂(ν.bind fun q => (d.weights ∅).joint (q, V)).map
        fun z => (d.weights ∅).undo z.1 z.2) -
      ∫ q, (q x : Amb n) ∂ν‖ ≤ 2*ε := by
  classical
  have hnormal := hN n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2
    R hR X Y J d hd hsm ∅ MeasurableSet.empty
  obtain ⟨hfin, -, hw, hu, -, -⟩ := hnormal
  have hA' : A.Nonempty := by
    obtain ⟨q, hq⟩ := hνA.exists
    exact ⟨q, hq⟩
  obtain ⟨q₀, hq₀⟩ := hA'
  have hjm : Measurable fun q : Config X n => (d.weights ∅).joint (q, V) :=
    (HistoryObservationKernel.measurable_joint (d.weights ∅) hw).comp measurable_prodMk_right
  let K : Kernel (Config X n) (State X Y n × d.Collection) :=
    Kernel.piecewise hA ⟨_, hjm⟩ (Kernel.const _ ((d.weights ∅).joint (q₀, V)))
  have hfib (q : Config X n) (hq : q ∈ A) :=
    undo_mean_fibre hN hn hR hd hsm (q, V) (hchart q hq) x hε (hm q hq)
  have hK (q : Config X n) (hq : q ∈ A) : K q = (d.weights ∅).joint (q, V) := by
    simp only [K, Kernel.piecewise_apply, ite_eq_left hq]
    rfl
  have : IsMarkovKernel K := by
    refine ⟨fun q => ?_⟩
    by_cases hq : q ∈ A
    · rw [hK q hq]
      exact (hfib q hq).1
    · have h : K q = (d.weights ∅).joint (q₀, V) := by
        simp only [K, Kernel.piecewise_apply, ite_eq_right hq, Kernel.const_apply]
      rw [h]
      exact (hfib q₀ hq₀).1
  have hbind : (ν.bind fun q => (d.weights ∅).joint (q, V)) = ν.bind K :=
    Measure.bind_congr_right (hνA.mono fun q hq => (hK q hq).symm)
  have hf : Measurable fun z : State X Y n × d.Collection =>
      (((d.weights ∅).undo z.1 z.2) x : Amb n) :=
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp hu)
  have hg : Measurable fun q' : Config X n => (q' x : Amb n) :=
    measurable_subtype_coe.comp (measurable_pi_apply x)
  have hnorm (v : Sph n) : ‖(v : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hcomp : (K ∘ₖ Kernel.const Unit ν) () = ν.bind K := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  have hmarkov : IsProbabilityMeasure (ν.bind K) := by
    rw [← hcomp]
    infer_instance
  have hi : Integrable (fun z => (((d.weights ∅).undo z.1 z.2) x : Amb n))
      ((K ∘ₖ Kernel.const Unit ν) ()) := by
    rw [hcomp]
    exact Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun z => (hnorm _).le)
  have hint := Kernel.integral_comp hi
  rw [hcomp, Kernel.const_apply] at hint
  have hu' : Measurable fun z : State X Y n × d.Collection => (d.weights ∅).undo z.1 z.2 := hu
  rw [hbind, integral_map hu'.aemeasurable hg.aestronglyMeasurable, hint]
  have hi1 : Integrable (fun q => ∫ z, (((d.weights ∅).undo z.1 z.2) x : Amb n) ∂K q) ν := by
    refine Integrable.of_bound
      (hf.stronglyMeasurable.integral_kernel (κ := K)).aestronglyMeasurable 1
      (ae_of_all _ fun q => ?_)
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (ae_of_all _ fun z => (hnorm _).le)).trans ?_
    rw [probReal_univ, mul_one]
  have hi2 : Integrable (fun q : Config X n => (q x : Amb n)) ν :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun q => (hnorm _).le)
  rw [← integral_sub hi1 hi2]
  refine (norm_integral_le_of_norm_le_const (C := 2*ε) (hνA.mono fun q hq => ?_)).trans ?_
  · rw [hK q hq]
    exact (hfib q hq).2
  · rw [probReal_univ, mul_one]

end SigmaModel.CalMeanStep
