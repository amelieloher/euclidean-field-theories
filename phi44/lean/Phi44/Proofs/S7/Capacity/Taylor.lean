module

public import Phi44.Proofs.S7.Capacity.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete affine approximation on a cell

Paper lines 1135–1138. Summing the change of a unit difference along
a shortest lifted path gives the power three halves in the error.
-/

open Matrix Finset

namespace Phi44.Proofs

/-- A field whose unit increments are Hölder continuous admits the
corresponding affine approximation on a lifted one-norm ball. -/
public theorem capacity_affine_error (f : Site → ℝ) (u v : Site)
    {A R : ℝ} (hA : 0 ≤ A) (hv : capacityOffsetSize v ≤ R)
    (h : ∀ w : Site, capacityOffsetSize w ≤ R → ∀ k : Fin 4,
      |f (u + w + Pi.single k 1) - f (u + w) - (f (u + Pi.single k 1) - f u)| ≤
        A * Real.sqrt (capacityOffsetSize w)) :
    |f (u + v) - f u -
        ∑ k : Fin 4, (f (u + Pi.single k 1) - f u) * (v k : ℝ)| ≤
      A * capacityOffsetSize v * Real.sqrt (capacityOffsetSize v) := by
  let G (w : Site) := f (u + w) - f u -
    ∑ k : Fin 4, (f (u + Pi.single k 1) - f u) * (w k : ℝ)
  let B := A * Real.sqrt (capacityOffsetSize v)
  have he (w : Site) (k : Fin 4) :
      G (w + Pi.single k 1) - G w =
        f (u + w + Pi.single k 1) - f (u + w) - (f (u + Pi.single k 1) - f u) := by
    have hs : ∑ i : Fin 4, (f (u + Pi.single i 1) - f u) * ((Pi.single k 1 : Site) i : ℝ) =
        f (u + Pi.single k 1) - f u := by
      rw [sum_eq_single k]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    simp only [G, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, hs, ← add_assoc]
    ring
  have hh (w : Site) (hw : capacityOffsetSize w ≤ capacityOffsetSize v) (k : Fin 4) :
      |G (w + Pi.single k 1) - G w| ≤ B := by
    rw [he]
    exact (h w (hw.trans hv) k).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) hA)
  have hg := capacity_abs_sub_lifted_path G v hh
  have h₀ : G 0 = 0 := by simp [G]
  rw [h₀, sub_zero] at hg
  exact hg.trans_eq (by dsimp only [B]; ring)

end Phi44.Proofs
