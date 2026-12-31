module

public import KPZ.Statements.Sec11.Units

/-! # Finite planar meshes for the unit-time gain estimate -/

open scoped ENNReal

namespace KPZ.WindowProof

/-- A square mesh covering the closed disk of radius `R`, with error at most `2r`.
Its size is bounded by the coordinate count squared. -/
public theorem plane_mesh (R r : ℝ) (hR : 1 ≤ R) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ (N : ℕ) (f : (Fin 2 → Fin N) → Plane),
      (N : ℝ) ≤ 5 * R / r ∧
        ∀ x : Plane, ‖x‖ ≤ R → ∃ j, ‖x - f j‖ ≤ 2 * r := by
  let K : ℕ := ⌈R / r⌉₊
  let f : (Fin 2 → Fin (2 * K + 1)) → Plane := fun j =>
    WithLp.toLp 2 (fun i => r * ((j i : ℕ) - (K : ℝ)))
  have hRat : 1 ≤ R / r := (le_div_iff₀ hr).2 (by linarith)
  have hK : R / r ≤ (K : ℝ) := Nat.le_ceil _
  have hK' : (K : ℝ) < R / r + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨2 * K + 1, f, ?_, ?_⟩
  · push_cast
    rw [mul_div_assoc]
    linarith
  intro x hx
  have hb (i : Fin 2) : -(K : ℝ) ≤ x i / r ∧ x i / r ≤ (K : ℝ) := by
    have hc : |x i| ≤ R := (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i :
      |x i| ≤ ‖x‖).trans hx
    have h := div_le_div_of_nonneg_right (abs_le.mp hc).1 hr.le
    have h' := div_le_div_of_nonneg_right (abs_le.mp hc).2 hr.le
    rw [neg_div] at h
    exact ⟨(neg_le_neg hK).trans h, h'.trans hK⟩
  have hb' (i : Fin 2) :
      0 ≤ ⌊x i / r⌋ + (K : ℤ) ∧ ⌊x i / r⌋ + (K : ℤ) ≤ 2 * (K : ℤ) := by
    have hl : -(K : ℤ) ≤ ⌊x i / r⌋ := by
      exact Int.le_floor.mpr (by simpa only [Int.cast_neg, Int.cast_natCast] using (hb i).1)
    have hu : ⌊x i / r⌋ ≤ (K : ℤ) :=
      Int.cast_le.mp ((Int.floor_le _).trans (by simpa only [Int.cast_natCast] using (hb i).2))
    omega
  let j : Fin 2 → Fin (2 * K + 1) := fun i =>
    ⟨(⌊x i / r⌋ + (K : ℤ)).toNat, by have := (hb' i).2; omega⟩
  have hj (i : Fin 2) : (j i : ℕ) = (⌊x i / r⌋ + (K : ℤ)).toNat := rfl
  have hfj (i : Fin 2) : f j i = r * (⌊x i / r⌋ : ℝ) := by
    change r * ((j i : ℕ) - (K : ℝ)) = _
    rw [hj, ← Int.cast_natCast, Int.toNat_of_nonneg (hb' i).1, Int.cast_add, Int.cast_natCast,
      add_sub_cancel_right]
  have hdiff (i : Fin 2) : |(x - f j) i| ≤ r := by
    change |x i - f j i| ≤ r
    rw [hfj, abs_le]
    have h₁ := (le_div_iff₀ hr).mp (Int.floor_le (x i / r))
    have h₂ := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (x i / r))
    constructor <;> linarith
  refine ⟨j, ?_⟩
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (by positivity)]
  have hs (i : Fin 2) : ‖(x - f j) i‖ ^ 2 ≤ r ^ 2 := by
    rw [Real.norm_eq_abs]
    gcongr
    exact hdiff i
  calc
    _ ≤ ∑ _i : Fin 2, r ^ 2 := Finset.sum_le_sum fun i _ => hs i
    _ ≤ (2 * r) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]; nlinarith [sq_nonneg r]

end KPZ.WindowProof
