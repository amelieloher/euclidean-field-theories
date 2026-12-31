module

public import SigmaModel.Statements.Exp.Local
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Bounded measurable factors for IntegrandBounded (L1435, L1481–L1486)

Closure properties used for the finite products and sums in a selected integrand.
-/

public section

namespace SigmaModel.IntegrandBounded

/-- The value and measurability requirements for a factor before sampling. -/
@[expose] def BoundedMeasurable {Ω E : Type*} [MeasurableSpace Ω] [Norm E]
    [MeasurableSpace E] (f : Ω → E) : Prop :=
  Measurable f ∧ ∃ K : ℝ, ∀ x, ‖f x‖ ≤ K

namespace BoundedMeasurable

variable {Ω E F : Type*} [MeasurableSpace Ω]

theorem const [Norm E] [MeasurableSpace E] (c : E) :
    BoundedMeasurable (fun _ : Ω => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem comp_continuous [SeminormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SeminormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] {f : Ω → E} {g : E → F}
    (hf : BoundedMeasurable f) (hg : Continuous g) : BoundedMeasurable (fun x => g (f x)) := by
  obtain ⟨K, hK⟩ := hf.2
  obtain ⟨D, hD⟩ :=
    (isCompact_closedBall (0 : E) K).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨hg.measurable.comp hf.1, D, fun x =>
    hD _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hK x)⟩

theorem add [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {f g : Ω → E} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x + g x) := by
  obtain ⟨K, hK⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, K + D, fun x =>
    (norm_add_le _ _).trans (add_le_add (hK x) (hD x))⟩

theorem neg [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableNeg E]
    {f : Ω → E} (hf : BoundedMeasurable f) : BoundedMeasurable (fun x => -f x) := by
  obtain ⟨K, hK⟩ := hf.2
  exact ⟨hf.1.neg, K, fun x => (norm_neg _).trans_le (hK x)⟩

theorem sub [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableNeg E] {f g : Ω → E} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul [NormedRing E] [MeasurableSpace E] [MeasurableMul₂ E]
    {f g : Ω → E} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x * g x) := by
  obtain ⟨K, hK⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.mul hg.1, K * D, fun x => (norm_mul_le _ _).trans
    (mul_le_mul (hK x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hK x)))⟩

theorem prodMk [SeminormedAddCommGroup E] [MeasurableSpace E]
    [SeminormedAddCommGroup F] [MeasurableSpace F] {f : Ω → E} {g : Ω → F}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => (f x, g x)) := by
  obtain ⟨K, hK⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.prodMk hg.1, max K D, fun x =>
    max_le_max (hK x) (hD x)⟩

theorem ite [Norm E] [MeasurableSpace E] {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) {f g : Ω → E}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => if p x then f x else g x) := by
  obtain ⟨K, hK⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.piecewise hp hg.1, max K D, fun x => ?_⟩
  change ‖(if p x then f x else g x)‖ ≤ max K D
  split
  · exact (hK x).trans (le_max_left _ _)
  · exact (hD x).trans (le_max_right _ _)

theorem finsetSum {ι : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (s : Finset ι) {f : ι → Ω → E} (h : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (Ω := Ω) (0 : E))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem finsetProd {ι : Type*} [NormedCommRing E] [MeasurableSpace E] [MeasurableMul₂ E]
    (s : Finset ι) {f : ι → Ω → E} (h : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (Ω := Ω) (1 : E))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tsum {ι : Type*} [Countable ι] [NormedAddCommGroup E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : ι → Ω → E} {D : ι → ℝ}
    (hm : ∀ i, Measurable (f i)) (hD : Summable D) (h : ∀ i x, ‖f i x‖ ≤ D i) :
    BoundedMeasurable (fun x => ∑' i, f i x) := by
  refine ⟨Measurable.tsum hm, ∑' i, D i, fun x => ?_⟩
  have hs := hD.of_nonneg_of_le (fun i => norm_nonneg (f i x)) (fun i => h i x)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun i => h i x) hD)

end BoundedMeasurable
end SigmaModel.IntegrandBounded
