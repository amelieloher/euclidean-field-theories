module

public import YMFlow.M1.Defs.Nodes
import YMFlow.Lib.Resolvent.Resolvent01
import YMFlow.Lib.Resolvent.Resolvent06

/-!
# Cubes: coordinates of the torus, the symmetries `Θ_k` and the folding map

Arithmetic in `ZMod n` (`n = L`) for the cubes of Statement 5.8: the values of `Θ_k = cubeSym R k`,
`x ∈ Y₀ ↔ Θ_k x ∈ cube k`, the disjointness of the cubes, and the folding map `Π` of the proof
(`fold`), which maps the cube `k` back onto `Y₀` and moves by at most one step.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Cubes

open YMFlow

variable {L : ℕ+}

theorem val_add_one' (y : Torus L) (hL : 2 ≤ (L : ℕ)) :
    (y + 1).val = if y.val + 1 < (L : ℕ) then y.val + 1 else 0 := by
  have h := Lib.Resolvent.val_add_cast y 1 (by omega)
  rw [Nat.cast_one] at h
  rw [h]
  have := ZMod.val_lt y
  split_ifs <;> omega

/-! ## The cubes -/

/-- Fewer than `2R` points remain: `L < M R + 2R`. -/
theorem lt_cubeCount_mul (R : ℕ) (hR : 0 < R) : (L : ℕ) < cubeCount (L : ℕ) R * R + 2 * R := by
  unfold cubeCount
  have h1 := Nat.div_add_mod (L : ℕ) (2 * R)
  have h2 := Nat.mod_lt (L : ℕ) (show 0 < 2 * R by omega)
  have : 2 * ((L : ℕ) / (2 * R)) * R = 2 * R * ((L : ℕ) / (2 * R)) := by ring
  omega

theorem cubeCount_even (L R : ℕ) : cubeCount L R % 2 = 0 := by
  unfold cubeCount; omega

/-- The value of `Θ_k y` at a coordinate of a point of `Y₀`. -/
theorem val_cubeSym_of_lt (R : ℕ) (hR : 0 < R) (k : CubeIdx (L : ℕ) R) (y : Pt (Torus L)) (γ : Dir)
    (hy : (y γ).val < R) :
    ((cubeSym R k).apply y γ).val =
      (k γ : ℕ) * R + (if (k γ : ℕ) % 2 = 1 then R - 1 - (y γ).val else (y γ).val) := by
  have hk := Lib.Resolvent.succ_mul_le (k γ)
  have e : ((k γ : ℕ) + 1) * R = (k γ : ℕ) * R + R := by ring
  rw [Lib.Resolvent.val_cubeSym R hR]
  generalize (k γ : ℕ) * R = a at *
  split_ifs <;> omega

end YMFlow.M1.Cubes
