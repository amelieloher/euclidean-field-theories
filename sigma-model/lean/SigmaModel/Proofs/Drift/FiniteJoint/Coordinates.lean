module

public import SigmaModel.Statements.Drift.FiniteParts
import SigmaModel.Proofs.Drift.MeanDirection.Coordinates
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Product tangent coordinates for DriftFiniteJointLaplace, L2217 and L2221–2224
-/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.DriftFiniteJoint

noncomputable section

abbrev FreeOutput (Y : Type) (o : Y) (d : ℕ) := ({y : Y // y ≠ o} × Fin d) → ℝ

@[expose] def unpin {Y : Type} [DecidableEq Y] {o : Y} {d : ℕ}
    (z : FreeOutput Y o d) : Y → Amb d :=
  fun y => if hy : y = o then 0 else WithLp.toLp 2 (fun i => z (⟨y, hy⟩, i))

@[expose] def predict {X Y : Type} [Fintype Y] {d : ℕ}
    (P : Matrix X Y ℝ) (v : Y → Amb d) : X → Amb d :=
  fun x => ∑ y, P x y • v y

@[expose] def predictedCoords {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (o : Y) (d : ℕ) (P : Matrix X Y ℝ) :
    (FreeOutput Y o d × ((X × Fin d) → ℝ)) ≃ₗ[ℝ] (X ⊕ {y : Y // y ≠ o} → Amb d) where
  toFun z := Sum.elim
    (fun x => predict P (unpin z.1) x + WithLp.toLp 2 (fun i => z.2 (x,i)))
    (fun y => WithLp.toLp 2 (fun i => z.1 (y,i)))
  invFun u := (fun z => u (.inr z.1) z.2,
    fun z => (u (.inl z.1) - predict P
      (unpin (fun i => u (.inr i.1) i.2)) z.1) z.2)
  left_inv z := by
    ext i <;> simp [predict, unpin]
  right_inv u := by
    funext i
    rcases i with x | y
    · ext j
      simp [predict, unpin, WithLp.toLp_ofLp]
    · ext j
      rfl
  map_add' z z' := by
    funext i
    rcases i with x | y
    · have h : unpin (o := o) (z.1 + z'.1) = unpin z.1 + unpin z'.1 := by
        funext y
        by_cases hy : y = o <;> simp [unpin, hy]
        rfl
      change predict P (unpin (z.1 + z'.1)) x +
        WithLp.toLp 2 (fun j => z.2 (x,j) + z'.2 (x,j)) = _
      rw [h]
      simp [predict, smul_add, Finset.sum_add_distrib]
      have hcoord : (WithLp.toLp 2 (fun j => z.2 (x,j) + z'.2 (x,j)) : Amb d) =
          WithLp.toLp 2 (fun j => z.2 (x,j)) + WithLp.toLp 2 (fun j => z'.2 (x,j)) := rfl
      rw [hcoord]
      abel
    · rfl
  map_smul' r z := by
    funext i
    rcases i with x | y
    · have h : unpin (o := o) (r • z.1) = r • unpin z.1 := by
        funext y
        by_cases hy : y = o <;> simp [unpin, hy]
        rfl
      change predict P (unpin (r • z.1)) x +
        WithLp.toLp 2 (fun j => r * z.2 (x,j)) = _
      rw [h]
      simp [predict, smul_add, Finset.smul_sum, smul_smul, mul_comm r]
      ext j
      simp [mul_comm r]
    · rfl

end

end SigmaModel.DriftFiniteJoint
