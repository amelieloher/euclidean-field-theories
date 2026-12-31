module

public import SigmaModel.Statements.Drift.MapRegularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Direction normalization for `DriftMapRegularity`, L2343–2348

The corrections are multilinear in the inserted directions.
Unit direction bounds therefore control smoothness and convergence
for arbitrary direction vectors.
-/

public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftMapRegularity

noncomputable section

def normalizedDirections {d m : ℕ} (w : Fin m → Amb d) (i : Fin m) : Amb d :=
  (1 + ‖w i‖)⁻¹ • w i

def directionFactor {d m : ℕ} (w : Fin m → Amb d) : ℝ := ∏ i, (1 + ‖w i‖)

theorem directionFactor_pos {d m : ℕ} (w : Fin m → Amb d) : 0 < directionFactor w :=
  prod_pos fun i _ => by positivity

theorem normalizedDirections_norm {d m : ℕ} (w : Fin m → Amb d) (i : Fin m) :
    ‖normalizedDirections w i‖ ≤ 1 := by
  have h : 0 < 1 + ‖w i‖ := by positivity
  rw [normalizedDirections, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h]
  exact inv_mul_le_one_of_le₀ (by linarith) h.le

theorem derivative_normalization {d m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (f : (X → Amb d) → ℝ) (I : Fin m → X) (w : Fin m → Amb d) :
    driftDerivative f I w = directionFactor w * driftDerivative f I (normalizedDirections w) := by
  unfold driftDerivative directionFactor
  have he : (fun i => Pi.single (I i) (w i)) =
      fun i => (1 + ‖w i‖) • (Pi.single (I i) (normalizedDirections w i) : X → Amb d) := by
    funext i
    have hp : (1 + ‖w i‖) ≠ 0 := by positivity
    simp [normalizedDirections, ← Pi.single_smul, smul_smul, hp]
  conv_lhs => rw [he]
  exact (iteratedFDeriv ℝ m f 0).map_smul_univ _ _

theorem finite_corrections_direction_normalization {d m : ℕ} {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (Q : Matrix Y X ℝ) (T : DriftTensors d X) (I : Fin m → Y) (w : Fin m → Amb d) (p : Fin 2) :
    (if p = 0 then (driftFiniteCorrections Q T m).1 I w else
      (driftFiniteCorrections Q T m).2 I w) =
      directionFactor w * (if p = 0 then (driftFiniteCorrections Q T m).1 I (normalizedDirections w)
        else (driftFiniteCorrections Q T m).2 I (normalizedDirections w)) := by
  unfold driftFiniteCorrections
  split_ifs <;> exact derivative_normalization _ I w

end

end SigmaModel.DriftMapRegularity
