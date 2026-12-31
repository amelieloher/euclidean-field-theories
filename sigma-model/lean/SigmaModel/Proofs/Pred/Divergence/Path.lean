module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! # Signed paths for CutDivergence (P2:L2386–2390). -/

public section

namespace SigmaModel.CutDiv

open Bg Bg.PathGeometry ObsLoads SigmaModel.Pred

abbrev PathIndex (d : Lattice) := Fin (coordinatePath d).length

def pathAxis (d : Lattice) (i : PathIndex d) : Fin 2 :=
  ((coordinatePath d).get i).1

def pathBase (d : Lattice) (i : PathIndex d) : Lattice :=
  pathOffset d (if ((coordinatePath d).get i).2 then i.val else i.val + 1)

def pathSign (d : Lattice) (i : PathIndex d) : ℝ :=
  if ((coordinatePath d).get i).2 then 1 else -1

theorem pathBase_norm (d : Lattice) (i : PathIndex d) :
    stepNorm (pathBase d i) ≤ stepNorm d := by
  have signed (a : Fin 2 × Bool) : stepNorm (signedStep a) = 1 := by
    rcases a with ⟨j, b⟩
    fin_cases j <;> cases b <;> simp [stepNorm, signedStep, latticeStep]
  have offset (j : ℕ) (hj : j ≤ (coordinatePath d).length) :
      stepNorm (pathOffset d j) ≤ j := by
    induction j with
    | zero => simp [offset_zero, stepNorm_zero]
    | succ j ih =>
      rw [offset_succ d ⟨j, hj⟩]
      exact (stepNorm_add_le _ _).trans (by
        rw [signed]
        exact Nat.add_le_add_right (ih (by omega)) 1)
  rw [← show (coordinatePath d).length = stepNorm d from length_coordinatePath d]
  unfold pathBase
  split
  · exact (offset _ i.isLt.le).trans i.isLt.le
  · exact (offset _ i.isLt).trans i.isLt

theorem pathIncrement_eq (f : Lattice → ℝ) (x d : Lattice) (i : PathIndex d) :
    pathSign d i * grad f (x + pathBase d i, pathAxis d i) =
      f (x + pathOffset d (i.val + 1)) - f (x + pathOffset d i.val) := by
  have hi := offset_succ d i
  let a := (coordinatePath d).get i
  change pathOffset d (i.val + 1) = pathOffset d i.val + signedStep a at hi
  by_cases ha : a.2 = true
  · have he : signedStep a = unitStep a.1 := by simp [signedStep, ha, latticeStep, unitStep]
    rw [he] at hi
    change (if a.2 then 1 else -1) *
      grad f (x + pathOffset d (if a.2 then i.val else i.val + 1), a.1) = _
    simp [ha, grad, hi, add_assoc]
  · have he : signedStep a = -unitStep a.1 := by simp [signedStep, ha, latticeStep, unitStep]
    rw [he] at hi
    change (if a.2 then 1 else -1) *
      grad f (x + pathOffset d (if a.2 then i.val else i.val + 1), a.1) = _
    simp [ha, grad, hi, add_assoc]

theorem sum_pathGrad (f : Lattice → ℝ) (x d : Lattice) :
    (∑ i : PathIndex d, pathSign d i * grad f (x + pathBase d i, pathAxis d i)) =
      f (x + d) - f x := by
  simp_rw [pathIncrement_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (x + pathOffset d (k + 1)) -
    f (x + pathOffset d k)), Finset.sum_range_sub (fun k => f (x + pathOffset d k)),
    offset_end, offset_zero, add_zero]

noncomputable def charge (x y : Lattice) (e : Edge) : ℝ :=
  ∑ i : PathIndex (y - x),
    if e = (x + pathBase (y - x) i, pathAxis (y - x) i)
    then pathSign (y - x) i else 0

theorem charge_abs (x y : Lattice) (e : Edge) :
    |charge x y e| ≤ stepNorm (y - x) := by
  classical
  unfold charge
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : PathIndex (y - x)) :
      |if e = (x + pathBase (y - x) i, pathAxis (y - x) i)
        then pathSign (y - x) i else 0| ≤ (1 : ℝ) := by
    unfold pathSign
    split <;> simp
    split <;> norm_num
  refine (Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_
  simp [PathIndex, length_coordinatePath, stepNorm]

theorem charge_support (x y : Lattice) (e : Edge) (he : charge x y e ≠ 0) :
    stepNorm (e.1 - x) ≤ stepNorm (y - x) := by
  classical
  by_contra! hn
  apply he
  unfold charge
  apply Finset.sum_eq_zero
  intro i _
  rw [ite_eq_right]
  intro h
  have hs := congrArg Prod.fst h
  simp only at hs
  rw [hs, add_sub_cancel_left] at hn
  exact (not_lt_of_ge (pathBase_norm (y - x) i)) hn

theorem charge_translate (x y t : Lattice) (e : Edge) :
    charge (x + t) (y + t) (e.1 + t, e.2) = charge x y e := by
  classical
  unfold charge
  rw [add_sub_add_right_eq_sub]
  apply Finset.sum_congr rfl
  intro i _
  rcases e with ⟨z, μ⟩
  simp only [Prod.mk.injEq]
  simp [add_right_comm x t]

theorem charge_div (x y z : Lattice) :
    div (charge x y) z = (if z = y then 1 else 0) - (if z = x then 1 else 0) := by
  classical
  let δ : Lattice → ℝ := fun w => if z = w then 1 else 0
  have hi (i : PathIndex (y - x)) :
      (∑ μ : Fin 2, ((if (z - unitStep μ, μ) =
            (x + pathBase (y - x) i, pathAxis (y - x) i)
          then pathSign (y - x) i else 0) -
          (if (z, μ) = (x + pathBase (y - x) i, pathAxis (y - x) i)
          then pathSign (y - x) i else 0))) =
      pathSign (y - x) i * grad δ (x + pathBase (y - x) i, pathAxis (y - x) i) := by
    rw [Finset.sum_sub_distrib]
    have h₁ (μ : Fin 2) :
        ((z - unitStep μ, μ) = (x + pathBase (y - x) i, pathAxis (y - x) i)) ↔
          μ = pathAxis (y - x) i ∧ z = x + pathBase (y - x) i + unitStep μ := by
      rw [Prod.mk.injEq, sub_eq_iff_eq_add, and_comm]
    simp only [h₁, Prod.mk.injEq, grad, δ]
    rw [Finset.sum_eq_single (pathAxis (y - x) i),
      Finset.sum_eq_single (pathAxis (y - x) i)]
    · simp only [and_true, true_and]
      split <;> split <;> simp_all
    · intro b _ hb
      simp [hb]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  unfold div charge
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [hi]
  rw [sum_pathGrad, add_sub_cancel]

end SigmaModel.CutDiv

