module

public import Phi44.Proofs.P1.OU.ObservationCharacteristic
import Mathlib.Data.Finset.Sort

/-!
# Ordering a finite set of observation times

The chronological enumeration extends to a monotone sequence with
initial endpoint zero. It reindexes any real linear combination of
the corresponding coordinates.
-/

open Filter MeasureTheory Set Topology Finset
open scoped NNReal

namespace Phi44.Proofs

/-- The order embedding of an observation set, with the initial time
zero and a constant extension after the last observation. -/
@[expose] public noncomputable def ouOrderedTimes (I : Finset ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | k + 1 => if hk : k < I.card then I.orderEmbOfFin rfl ⟨k, hk⟩ else I.sup id

/-- The chronological schedule is monotone. -/
public theorem ou_ordered_times_mono (I : Finset ℝ≥0) : Monotone (ouOrderedTimes I) := by
  intro i j hij
  cases i with
  | zero => exact zero_le
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      by_cases hj : j < I.card
      · have hi : i < I.card := Nat.lt_of_le_of_lt (by omega) hj
        simp only [ouOrderedTimes, dite_eq_left hi, dite_eq_left hj]
        exact (I.orderEmbOfFin rfl).monotone (show (⟨i, hi⟩ : Fin I.card) ≤ ⟨j, hj⟩ by exact Nat.le_of_succ_le_succ hij)
      · by_cases hi : i < I.card
        · simp only [ouOrderedTimes, dite_eq_left hi, dite_eq_right hj]
          exact le_sup (f := id) (I.orderEmbOfFin_mem rfl ⟨i, hi⟩)
        · simp only [ouOrderedTimes, dite_eq_right hi, dite_eq_right hj, le_rfl]

/-- Pull a family of scalar weights back to the chronological order. -/
@[expose] public noncomputable def ouOrderedWeights {n : ℕ} (I : Finset ℝ≥0)
    (a : I × Fin n → ℝ) (k : ℕ) (j : Fin n) : ℝ :=
  if hk : k < I.card then a (I.orderIsoOfFin rfl ⟨k, hk⟩, j) else 0

/-- The chronological reindexing keeps the weighted sum of the time
and coordinate observations unchanged. -/
public theorem ou_ordered_observation_sum {n : ℕ} (I : Finset ℝ≥0) (a : I × Fin n → ℝ)
    (V : ℝ≥0 → Fin n → ℝ) :
    (∑ k : I × Fin n, a k * V k.1 k.2) =
      ∑ k ∈ range I.card, ∑ j : Fin n, ouOrderedWeights I a k j * V (ouOrderedTimes I (k + 1)) j := by
  rw [Fintype.sum_prod_type, sum_range]
  rw [← (I.orderIsoOfFin rfl).toEquiv.sum_comp (fun i : I => ∑ j : Fin n, a (i, j) * V i j)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [ouOrderedWeights, ouOrderedTimes, dite_eq_left k.isLt]
  rfl

end Phi44.Proofs
