module

public import SigmaModel.Proofs.Lift.Preliminary.Predictions
public import SigmaModel.Proofs.Lift.PredMatrices.Closed.LiftPredMatrices

/-! Free prediction products on absolute levels, used in L4661. -/

public section

open scoped Matrix

namespace SigmaModel.PinPreliminary

/-- Finite free prediction indexed by its two absolute levels. -/
noncomputable def predBetween (X : TorusChain) (g : ℕ → StepGrid)
    (C : ℕ → Lattice → Lattice → ℝ) (i j : ℕ) (x : X.Grp i) (y : X.Grp j) : ℝ :=
  if h : i ≤ j then X.liftPred g C i (j - i) x
    (cast (congrArg X.Grp (Nat.add_sub_of_le h).symm) y) else 0

theorem predBetween_add (X : TorusChain) (g : ℕ → StepGrid)
    (C : ℕ → Lattice → Lattice → ℝ) (i m : ℕ) :
    predBetween X g C i (i + m) = X.liftPred g C i m := by
  funext x y
  unfold predBetween
  rw [dite_eq_left (Nat.le_add_right i m)]
  have aux (d : ℕ) (hd : d = m) (he : i + m = i + d) :
      X.liftPred g C i d x (cast (congrArg X.Grp he) y) = X.liftPred g C i m x y := by
    subst d
    rfl
  exact aux _ (by omega) (by omega)

theorem predBetween_self (X : TorusChain) (g : ℕ → StepGrid)
    (C : ℕ → Lattice → Lattice → ℝ) (i : ℕ) :
    predBetween X g C i i = kerOne := by
  have h := predBetween_add X g C i 0
  rw [LiftPreliminary.pred_zero] at h
  exact h

theorem predBetween_succ {X : TorusChain} {g : ℕ → StepGrid}
    {C : ℕ → Lattice → Lattice → ℝ} {κ : ℕ → Lattice → ℝ}
    {A : ℕ → ℝ} {F : FormClass} (hg : ∀ j, (g j).IsRegular A)
    (hκ : ∀ j, IsForm F (κ j)) (ht : IsFreeTower g κ C) (i j : ℕ)
    (hij : i ≤ j) (hX : (X.per j).IsCoarse (g j) (X.per (j + 1))) :
    ∀ x y, predBetween X g C i (j + 1) x y =
      ∑ z, predBetween X g C i j x z * X.liftPred g C j 1 z y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  intro x y
  have he := predBetween_add X g C i (m + 1)
  have h' := predBetween_add X g C i m
  -- Addition of one on the right is definitionally successor.
  change predBetween X g C i (i + (m + 1)) x y = _
  rw [he, h']
  have h := LiftPreliminary.pred_succ hg hκ ht i m hX
  rw [h]
  simp only [TorusChain.liftPred, predChain, Nat.add_zero, ObsFold.kerMul_one_left,
    Matrix.mul_apply, Matrix.of_apply]

end SigmaModel.PinPreliminary
