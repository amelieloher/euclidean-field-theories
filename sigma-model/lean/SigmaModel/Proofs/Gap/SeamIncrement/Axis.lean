module

public import SigmaModel.Defs.Cal.Sampling

/-! # Regular mesh coordinates in the seam comparison, P2:L5821–5823. -/

public section

namespace SigmaModel.GapSeamIncrement

open Compact Cal

variable {K R : ℕ}

/-- Coordinates within a regular interval recover its owner and offset. -/
theorem regular_axisCell (hK : 0 < K) {j t : ℕ} (hj : 0 < j) (ht : t < K) :
    axisCell K R (K * j + R % K + t) = j := by
  unfold axisCell
  have hmul := Nat.mul_le_mul_left K hj
  rw [ite_eq_right (by omega), show K * j + R % K + t - R % K = t + K * j by omega,
    Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt ht, zero_add]

/-- A full regular period recovers quotient and remainder after wrapping. -/
theorem regular_period_coords {w j t : ℕ} (hw : 0 < w) (ht : t < K) :
    (K * j + t) % (K * w) = K * (j % w) + t := by
  have hmod := Nat.mod_lt j hw
  have hlt : K * (j % w) + t < K * w := by
    have hle := Nat.mul_le_mul_left K (show j % w + 1 ≤ w by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega
  have he : K * j + t = K * (j % w) + t + (K * w) * (j / w) := by
    conv_lhs =>
      rw [← Nat.mod_add_div j w, Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- A nonexceptional spin coordinate is on a mesh line exactly when its offset is zero. -/
theorem terminalAxis_regular (hK : 0 < K) {j t : ℕ} (hj : 0 < j) (hj' : j < R / K)
    (ht : t < K) : K * j + R % K + t ∈ terminalAxis K R ↔ t = 0 := by
  simp only [terminalAxis, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨u, hu, he⟩
    have hp : 0 < K * j := Nat.mul_pos hK hj
    have hu' : u ≠ 0 := by
      rintro rfl
      simp [terminalStart] at he
      omega
    rw [terminalStart, ite_eq_right hu'] at he
    have hh : (K * j + R % K + t - R % K) % K = t := by
      rw [show K * j + R % K + t - R % K = t + K * j by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    rw [← he, show K * u + R % K - R % K = K * u by omega, Nat.mul_mod_right] at hh
    exact hh.symm
  · rintro rfl
    exact ⟨j, hj', by simp [terminalStart, hj.ne']⟩

theorem terminalAxis_full {w j t : ℕ} (hK : 0 < K) (hj : j < w) (ht : t < K) :
    K * j + t ∈ terminalAxis K (K * w) ↔ t = 0 := by
  simp only [terminalAxis, Finset.mem_image, Finset.mem_range,
    Nat.mul_div_cancel_left _ hK, terminalStart, Nat.mul_mod_right, ite_self, add_zero]
  constructor
  · rintro ⟨u, _, he⟩
    have hh : (K * j + t) % K = t := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    rw [← he, Nat.mul_mod_right] at hh
    exact hh.symm
  · rintro rfl
    exact ⟨j, hj, by simp⟩

theorem full_axisCell {w j t : ℕ} (hK : 0 < K) (ht : t < K) :
    axisCell K (K * w) (K * j + t) = j := by
  simp only [axisCell, Nat.mul_mod_right, add_zero, Nat.sub_zero]
  by_cases hj : j = 0
  · simp [hj, ht]
  · have hm := Nat.mul_le_mul_left K (show 1 ≤ j by omega)
    rw [Nat.mul_one] at hm
    rw [ite_eq_right (by omega), add_comm, Nat.add_mul_div_left _ _ hK,
      Nat.div_eq_of_lt ht, zero_add]

theorem regular_coords (hK : 0 < K) {x : ℕ} (hx : x < R) (hx₀ : K + R % K ≤ x) :
    let j := axisCell K R x
    let t := (x - R % K) % K
    0 < j ∧ j < R / K ∧ t < K ∧ x = K * j + R % K + t := by
  dsimp only
  rw [axisCell, ite_eq_right (not_lt_of_ge hx₀)]
  have hdiv := Nat.div_add_mod (x - R % K) K
  have hR := Nat.div_add_mod R K
  have hlt : K * ((x - R % K) / K) < K * (R / K) := by omega
  exact ⟨(Nat.le_div_iff_mul_le hK).mpr (by omega), Nat.lt_of_mul_lt_mul_left hlt,
    Nat.mod_lt _ hK, by omega⟩

end SigmaModel.GapSeamIncrement
