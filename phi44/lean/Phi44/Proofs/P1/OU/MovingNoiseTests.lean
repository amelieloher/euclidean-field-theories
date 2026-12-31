module

public import Phi44.Proofs.P1.OU.LinearMovingTest
import Phi44.Proofs.P1.OU.LinearWeakIncrements
import Mathlib.Order.Interval.Set.Union
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Space-time tests for a moving Schwartz test

The cumulative indicators in the left-step approximation select
exactly one slab on the union of the half-open time intervals.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Phi44.Proofs

/-- The actual moving deterministic test on a time slab. -/
@[expose] public noncomputable def ouMovingNoise (a b : ℝ) (v : ℝ → SchwartzTestFn) :
    ℝ × Space → ℝ :=
  (Ioc a b ×ˢ univ).indicator (fun z => v z.1 z.2)

/-- The moving noise test is measurable for a continuous Schwartz orbit. -/
public theorem ou_moving_noise_measurable {a b : ℝ} {v : ℝ → SchwartzTestFn}
    (hv : ContinuousOn v (Icc a b)) : Measurable (ouMovingNoise a b v) := by
  classical
  let J := SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space ℝ
  have hC : ContinuousOn (fun z : ℝ × Space => J (v z.1) z.2) (Ioc a b ×ˢ univ) := by
    have h₁ : ContinuousOn (fun z : ℝ × Space => J (v z.1)) (Ioc a b ×ˢ univ) := J.continuous.comp_continuousOn
      (hv.comp continuous_fst.continuousOn
        (fun z (hz : z ∈ Ioc a b ×ˢ univ) => ⟨hz.1.1.le, hz.1.2⟩))
    exact h₁.eval continuous_snd.continuousOn
  have hh := hC.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
    (measurableSet_Ioc.prod MeasurableSet.univ)
  convert hh using 1
  funext z
  by_cases hz : z ∈ Ioc a b ×ˢ (univ : Set Space) <;> simp [ouMovingNoise, hz, J]

/-- At a point in a slab, the actual left-step test is evaluation at its
left endpoint. -/
public theorem ou_moving_step_on_slab (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0)
    (N : ℕ) {k : ℕ} (hk : k < N) (v : ℝ → SchwartzTestFn) {s : ℝ}
    (hs : s ∈ Ioc (t k) (t (k + 1))) (y : Space) :
    ouMovingStep t N v (s, y) = v (t k) y := by
  have hs0 : 0 ≤ s := (h0.trans (ht (Nat.zero_le k))).trans hs.1.le
  unfold ouMovingStep
  rw [Finset.sum_apply]
  refine (Finset.sum_eq_single k (fun j _ hjk => ?_) (fun hh => False.elim (hh (Finset.mem_range.mpr hk)))).trans ?_
  · rcases lt_or_gt_of_ne hjk with h | h
    · have hnot : ¬ s ≤ t (j + 1) := not_le.mpr ((ht h).trans_lt hs.1)
      have hnot' : ¬ s ≤ t j := not_le.mpr ((ht h.le).trans_lt hs.1)
      simp [timeTestFn, hnot, hnot']
    · have hle : s ≤ t j := hs.2.trans (ht h)
      have hle' : s ≤ t (j + 1) := hle.trans (ht (Nat.le_succ j))
      simp [timeTestFn, hs0, hle, hle']
  · simp [timeTestFn, hs0, hs.2, not_le.mpr hs.1]

/-- Outside its time interval the left-step test vanishes. -/
public theorem ou_moving_step_off_interval (t : ℕ → ℝ) (ht : Monotone t) (N : ℕ)
    (v : ℝ → SchwartzTestFn) {s : ℝ} (hs : s ∉ Ioc (t 0) (t N)) (y : Space) :
    ouMovingStep t N v (s, y) = 0 := by
  unfold ouMovingStep
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjN := Finset.mem_range.mp hj
  by_cases hs0 : 0 ≤ s
  · rcases le_or_gt s (t 0) with h | h
    · have h₁ : s ≤ t j := h.trans (ht (Nat.zero_le j))
      have h₂ : s ≤ t (j + 1) := h₁.trans (ht (Nat.le_succ j))
      simp [timeTestFn, hs0, h₁, h₂]
    · have h₁ : ¬ s ≤ t (j + 1) := fun hle => hs ⟨h, hle.trans (ht hjN)⟩
      have h₂ : ¬ s ≤ t j := fun hle => h₁ (hle.trans (ht (Nat.le_succ j)))
      simp [timeTestFn, h₁, h₂]
  · simp [timeTestFn, hs0]

/-- Every observation time in the interval belongs to one slab of the
monotone partition. -/
public theorem ou_moving_step_at_time (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0)
    (N : ℕ) (v : ℝ → SchwartzTestFn) {s : ℝ} (hs : s ∈ Ioc (t 0) (t N)) :
    ∃ k < N, s ∈ Ioc (t k) (t (k + 1)) ∧ ∀ y, ouMovingStep t N v (s, y) = v (t k) y := by
  obtain ⟨k, hk, hks⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc N t hs)
  exact ⟨k, Finset.mem_range.mp hk, hks, ou_moving_step_on_slab t ht h0 N (Finset.mem_range.mp hk) v hks⟩

end Phi44.Proofs
