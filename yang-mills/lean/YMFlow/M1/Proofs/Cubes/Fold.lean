module

public import YMFlow.M1.Proofs.Cubes.Coord
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# Cubes: the folding map `Π`

`Π` (proof of Statement 5.8, Step 2) maps a point of the interval `k` of an axis to its position in
`{0, …, R-1}`, reflected when `k` is odd, and the remaining points to `0`. It agrees with `Θ_k⁻¹` on the
cube `k` and it moves neighbouring points to neighbouring or equal points.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Cubes

open YMFlow

variable {L : ℕ+}

/-- The folding of the coordinate value `v` (`M` intervals of `R` points). -/
def foldN (M R v : ℕ) : ℕ := if v < M * R then (if v / R % 2 = 1 then R - 1 - v % R else v % R) else 0

/-- The folding of a coordinate of the torus. -/
def fold (R : ℕ) (z : Torus L) : Torus L := ((foldN (cubeCount (L : ℕ) R) R z.val : ℕ) : Torus L)

/-- The folding map `Π` of the points. -/
def foldPt (R : ℕ) (x : Pt (Torus L)) : Pt (Torus L) := fun γ => fold R (x γ)

theorem foldN_zero (M R : ℕ) : foldN M R 0 = 0 := by simp [foldN]

theorem foldN_of_ge {M R v : ℕ} (h : M * R ≤ v) : foldN M R v = 0 := by simp [foldN, not_lt.2 h]

theorem foldN_lt {M R : ℕ} (hR : 0 < R) (v : ℕ) : foldN M R v < R := by
  unfold foldN
  have := Nat.mod_lt v hR
  split_ifs <;> omega

theorem foldN_cube {M R k j : ℕ} (hk : k < M) (hj : j < R) :
    foldN M R (k * R + j) = if k % 2 = 1 then R - 1 - j else j := by
  have h1 : (k * R + j) / R = k := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have h2 : (k * R + j) % R = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h3 : k * R + j < M * R := by
    have := Nat.mul_le_mul_right R (show k + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this
    omega
  simp only [foldN, h3, if_true, h1, h2]

theorem foldN_step {M R v L : ℕ} (hR : 0 < R) (hM : M % 2 = 0) (hML : M * R ≤ L) (hv : v < L) :
    foldN M R (if v + 1 < L then v + 1 else 0) = foldN M R v + 1 ∨
      foldN M R v = foldN M R (if v + 1 < L then v + 1 else 0) + 1 ∨
      foldN M R (if v + 1 < L then v + 1 else 0) = foldN M R v := by
  by_cases h : v < M * R
  · have hj : v % R < R := Nat.mod_lt v hR
    have hk : v / R < M := (Nat.div_lt_iff_lt_mul hR).2 h
    have hv' : v = v / R * R + v % R := by
      have := Nat.div_add_mod v R
      rw [mul_comm] at this
      omega
    generalize v / R = k at *
    generalize v % R = j at *
    subst hv'
    have hkM : (k + 1) * R ≤ M * R := Nat.mul_le_mul_right R hk
    rw [Nat.succ_mul] at hkM
    by_cases hj1 : j + 1 < R
    · have e : k * R + j + 1 = k * R + (j + 1) := by ring
      rw [if_pos (by omega), e, foldN_cube hk hj1, foldN_cube hk hj]
      split_ifs <;> omega
    · have hjR : j = R - 1 := by omega
      by_cases hk1 : k + 1 < M
      · have hk2 : (k + 1 + 1) * R ≤ M * R := Nat.mul_le_mul_right R hk1
        rw [Nat.succ_mul, Nat.succ_mul] at hk2
        have e : k * R + j + 1 = (k + 1) * R + 0 := by rw [Nat.succ_mul]; omega
        rw [if_pos (by omega), e, foldN_cube hk1 hR, foldN_cube hk hj]
        right; right
        have : (k + 1) % 2 = 1 ↔ ¬ k % 2 = 1 := by omega
        split_ifs <;> omega
      · have hkodd : k % 2 = 1 := by omega
        have e2 : M * R = k * R + R := by rw [show M = k + 1 by omega, Nat.succ_mul]
        rw [foldN_cube hk hj, if_pos hkodd]
        right; right
        split_ifs with h2
        · rw [foldN_of_ge (show M * R ≤ k * R + j + 1 by omega)]; omega
        · rw [foldN_zero]; omega
  · rw [foldN_of_ge (show M * R ≤ v by omega)]
    right; right
    split_ifs with h2
    · exact foldN_of_ge (by omega)
    · exact foldN_zero M R

theorem val_fold {R : ℕ} (hR : 0 < R) (hRL : R ≤ (L : ℕ)) (z : Torus L) :
    (fold R z).val = foldN (cubeCount (L : ℕ) R) R z.val :=
  ZMod.val_cast_of_lt (lt_of_lt_of_le (foldN_lt hR _) hRL)

theorem val_fold_lt {R : ℕ} (hR : 0 < R) (hRL : R ≤ (L : ℕ)) (z : Torus L) : (fold R z).val < R := by
  rw [val_fold hR hRL]; exact foldN_lt hR _

/-- `Π` moves by at most one step. -/
theorem fold_step {R : ℕ} (hR : 0 < R) (hL : 2 ≤ (L : ℕ)) (z : Torus L) :
    fold R (z + 1) = fold R z + 1 ∨ fold R z = fold R (z + 1) + 1 ∨ fold R (z + 1) = fold R z := by
  unfold fold
  rw [val_add_one' z hL]
  rcases foldN_step (L := (L : ℕ)) hR (cubeCount_even _ R) (Lib.Resolvent.cubeCount_mul_le R) (ZMod.val_lt z)
    with h | h | h
  · left; rw [h]; push_cast; ring
  · right; left; rw [h]; push_cast; ring
  · right; right; rw [h]

/-- `Π ∘ Θ_k` is the identity on `Y₀`, coordinatewise. -/
theorem fold_cubeSym {R : ℕ} (hR : 0 < R) (k : CubeIdx (L : ℕ) R) (y : Pt (Torus L)) (γ : Dir)
    (hy : (y γ).val < R) : fold R ((cubeSym R k).apply y γ) = y γ := by
  unfold fold
  rw [val_cubeSym_of_lt R hR k y γ hy,
    foldN_cube (k γ).2 (show (if (k γ : ℕ) % 2 = 1 then R - 1 - (y γ).val else (y γ).val) < R by
      split_ifs <;> omega)]
  have : (if (k γ : ℕ) % 2 = 1 then R - 1 - (if (k γ : ℕ) % 2 = 1 then R - 1 - (y γ).val else (y γ).val)
      else (if (k γ : ℕ) % 2 = 1 then R - 1 - (y γ).val else (y γ).val)) = (y γ).val := by
    split_ifs <;> omega
  rw [this, ZMod.natCast_zmod_val]

/-- `Θ_k ∘ Π` is the identity on the cube `k`. -/
theorem cubeSym_foldPt {R : ℕ} (hR : 0 < R) (hRL : R ≤ (L : ℕ)) (k : CubeIdx (L : ℕ) R)
    (x : Pt (Torus L)) (hx : InCubeK R k x) : (cubeSym R k).apply (foldPt R x) = x := by
  funext γ
  apply ZMod.val_injective
  have hlt : (foldPt R x γ).val < R := val_fold_lt hR hRL _
  rw [val_cubeSym_of_lt R hR k _ γ hlt]
  simp only [foldPt]
  rw [val_fold hR hRL]
  obtain ⟨h1, h2⟩ := hx γ
  have e : (x γ).val = (k γ : ℕ) * R + ((x γ).val - (k γ : ℕ) * R) := by omega
  rw [e, foldN_cube (k γ).2 (by omega)]
  generalize (k γ : ℕ) * R = a at *
  split_ifs <;> omega

end YMFlow.M1.Cubes
