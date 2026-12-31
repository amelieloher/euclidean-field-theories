module

public import SigmaModel.Statements.Obs.Edges
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Square symmetries of the preliminary lift (EdgeLift, L871, L6699–L6704)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open scoped Matrix

def shift (i : Fin 2) : Lattice := if i = 0 then 0 else -unitStep 0

def rotate (β : EdgeCoef) (z : Lattice) (i j : Fin 2) : ℝ :=
  turnSign i * turnSign j * β (quarterTurn z + shift j - shift i) (1 - i) (1 - j)

def adjoint (β : EdgeCoef) (z : Lattice) (i j : Fin 2) : ℝ := β (-z) j i

noncomputable def rotateAverage (β : EdgeCoef) (z : Lattice) (i j : Fin 2) : ℝ :=
  (β z i j + rotate β z i j + rotate (rotate β) z i j +
    rotate (rotate (rotate β)) z i j) / 4

noncomputable def selfAdjointAverage (β : EdgeCoef) (z : Lattice) (i j : Fin 2) : ℝ :=
  (β z i j + adjoint β z i j) / 2

theorem quarter_add (x y : Lattice) : quarterTurn (x + y) = quarterTurn x + quarterTurn y := by
  ext i
  fin_cases i <;> simp [quarterTurn, add_comm]

theorem quarter_sub (x y : Lattice) : quarterTurn (x - y) = quarterTurn x - quarterTurn y := by
  ext i
  fin_cases i <;> simp [quarterTurn, sub_eq_add_neg, add_comm]

private theorem quarter_neg (x : Lattice) : quarterTurn (-x) = -quarterTurn x := by
  ext i
  fin_cases i <;> simp [quarterTurn]

private theorem sign_sq (i : Fin 2) : turnSign i * turnSign i = 1 := by
  fin_cases i <;> norm_num [turnSign]

theorem turnEdge_eq (e : EdgeOf Lattice) :
    turnEdge e = (quarterTurn e.1 + shift e.2, 1 - e.2) := by
  rcases e with ⟨x, i⟩
  revert i
  rw [Fin.forall_fin_two]
  constructor <;> simp [turnEdge, shift, sub_eq_add_neg]

theorem edgeKer_rotate (β : EdgeCoef) (e f : EdgeOf Lattice) :
    edgeKer (rotate β) e f = turnSign e.2 * turnSign f.2 * edgeKer β (turnEdge e) (turnEdge f) := by
  simp only [edgeKer, rotate, turnEdge_eq, quarter_sub]
  congr 2
  abel

theorem fixed_iff_turn (β : EdgeCoef) : rotate β = β ↔ β.IsTurnInvariant := by
  constructor
  · intro he e f
    have h := edgeKer_rotate β e f
    rw [he] at h
    have hs : (turnSign e.2 * turnSign f.2) ^ 2 = 1 := by
      rw [mul_pow, pow_two, pow_two, sign_sq, sign_sq, one_mul]
    rw [h, ← mul_assoc, ← pow_two, hs, one_mul]
  · intro h
    ext z i j
    have hr := edgeKer_rotate β (0, i) (z, j)
    have ht := h (0, i) (z, j)
    rw [ht, ← mul_assoc, ← pow_two, mul_pow, pow_two, pow_two, sign_sq, sign_sq,
      one_mul, one_mul] at hr
    simpa [edgeKer] using hr

private theorem step_head : Matrix.vecHead (unitStep 0) = 1 := by decide

private theorem step_tail_head : Matrix.vecHead (Matrix.vecTail (unitStep 0)) = 0 := by decide

private theorem step_head' : Matrix.vecHead (Pi.single (0 : Fin 2) (1 : ℤ)) = 1 := step_head

private theorem step_tail_head' :
    Matrix.vecHead (Matrix.vecTail (Pi.single (0 : Fin 2) (1 : ℤ))) = 0 := step_tail_head

private theorem rotation_twice (β : EdgeCoef) (z : Lattice) (i j : Fin 2) :
    rotate (rotate β) z i j = β (-z - unitStep j + unitStep i) i j := by
  revert i j
  simp only [Fin.forall_fin_two]
  constructor <;> constructor <;>
    norm_num [rotate, turnSign, shift, quarterTurn, unitStep] <;>
    congr 1 <;> ext k <;> fin_cases k <;>
    simp [step_head', step_tail_head', sub_eq_add_neg, add_comm]

private theorem rotation_four (β : EdgeCoef) :
    rotate (rotate (rotate (rotate β))) = β := by
  ext z i j
  rw [rotation_twice, rotation_twice]
  congr 1
  abel

theorem turn_average_fixed (β : EdgeCoef) : rotate (rotateAverage β) = rotateAverage β := by
  ext z i j
  have h := congrFun (congrFun (congrFun (rotation_four β) z) i) j
  simp only [rotateAverage, rotate, mul_div, mul_add] at *
  linarith

private theorem adjoint_rotate (β : EdgeCoef) : adjoint (rotate β) = rotate (adjoint β) := by
  ext z i j
  simp only [adjoint, rotate, quarter_neg]
  rw [mul_comm (turnSign j)]
  congr 2
  abel

theorem average_symm (β : EdgeCoef) : adjoint (selfAdjointAverage β) = selfAdjointAverage β := by
  ext z i j
  simp [adjoint, selfAdjointAverage, add_comm]

theorem average_turn_of_turn {β : EdgeCoef} (h : rotate β = β) :
    rotate (selfAdjointAverage β) = selfAdjointAverage β := by
  ext z i j
  have h' : rotate (adjoint β) = adjoint β := by rw [← adjoint_rotate, h]
  have he := congrFun (congrFun (congrFun h z) i) j
  have he' := congrFun (congrFun (congrFun h' z) i) j
  simp [selfAdjointAverage, rotate, mul_div, mul_add] at *
  linarith

theorem adjoint_swap (β : EdgeCoef) : adjoint β.swap = EdgeCoef.swap (adjoint β) := by
  ext z i j
  simp only [adjoint, EdgeCoef.swap]
  congr 1
  ext k
  fin_cases k <;> simp [swapAxes]

theorem swap_swap (β : EdgeCoef) : β.swap.swap = β := by
  ext z i j
  simp [EdgeCoef.swap, swapAxes_swapAxes]

private theorem swap_rotate_swap (β : EdgeCoef) :
    EdgeCoef.swap (rotate β.swap) = rotate (rotate (rotate β)) := by
  ext z i j
  rw [rotation_twice]
  revert i j
  simp only [Fin.forall_fin_two]
  constructor <;> constructor <;>
    norm_num [EdgeCoef.swap, rotate, turnSign, shift, swapAxes, quarterTurn, unitStep] <;>
    congr 1 <;> ext k <;> fin_cases k <;>
    simp [step_head', step_tail_head', sub_eq_add_neg, add_comm]

theorem swap_turn {β : EdgeCoef} (h : rotate β = β) : rotate β.swap = β.swap := by
  have h' := swap_rotate_swap β
  simp only [h] at h'
  have he := congrArg EdgeCoef.swap h'
  rwa [swap_swap] at he

private def formTerm (β : EdgeCoef) (z : Lattice) (i j : Fin 2) : ℝ :=
  β (z + unitStep i - unitStep j) i j - β (z + unitStep i) i j -
    β (z - unitStep j) i j + β z i j

private theorem formTerm_rotate (β : EdgeCoef) (z : Lattice) (i j : Fin 2) :
    formTerm (rotate β) z i j = formTerm β (quarterTurn z) (1 - i) (1 - j) := by
  have h0 : quarterTurn (unitStep 0) = unitStep 1 := by decide
  have h1 : quarterTurn (unitStep 1) = -unitStep 0 := by decide
  revert i j
  simp only [Fin.forall_fin_two]
  constructor <;> constructor <;>
    norm_num [formTerm, rotate, quarter_add, quarter_sub, quarter_neg, turnSign, shift, h0, h1,
      sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

theorem form_rotate (β : EdgeCoef) (z : Lattice) :
    formOfEdge (rotate β) z = formOfEdge β (quarterTurn z) := by
  change (∑ i, ∑ j, formTerm (rotate β) z i j) = _
  simp only [formTerm_rotate, Fin.sum_univ_two]
  change formTerm β (quarterTurn z) 1 1 + formTerm β (quarterTurn z) 1 0 +
      (formTerm β (quarterTurn z) 0 1 + formTerm β (quarterTurn z) 0 0) = _
  change _ = ∑ i, ∑ j, formTerm β (quarterTurn z) i j
  simp only [Fin.sum_univ_two]
  ring

theorem form_adjoint (β : EdgeCoef) (z : Lattice) :
    formOfEdge (adjoint β) z = formOfEdge β (-z) := by
  have he (i j : Fin 2) : formTerm (adjoint β) z i j = formTerm β (-z) j i := by
    simp only [formTerm, adjoint, neg_add, sub_eq_add_neg]
    ring_nf
  change (∑ i, ∑ j, formTerm (adjoint β) z i j) = _
  simp_rw [he]
  exact Finset.sum_comm

theorem form_swap (β : EdgeCoef) (z : Lattice) :
    formOfEdge β.swap z = formOfEdge β (swapAxes z) := by
  have hstep (i : Fin 2) : swapAxes (unitStep i) = unitStep (1 - i) := by
    fin_cases i <;> decide
  have hadd (x y : Lattice) : swapAxes (x + y) = swapAxes x + swapAxes y := by
    ext i
    fin_cases i <;> simp [swapAxes]
  have he (i j : Fin 2) : formTerm β.swap z i j = formTerm β (swapAxes z) (1 - i) (1 - j) := by
    simp [formTerm, EdgeCoef.swap, swapAxes_sub, hadd, hstep]
  change (∑ i, ∑ j, formTerm β.swap z i j) = _
  simp only [he, Fin.sum_univ_two]
  change formTerm β (swapAxes z) 1 1 + formTerm β (swapAxes z) 1 0 +
      (formTerm β (swapAxes z) 0 1 + formTerm β (swapAxes z) 0 0) = _
  change _ = ∑ i, ∑ j, formTerm β (swapAxes z) i j
  simp only [Fin.sum_univ_two]
  ring

end SigmaModel.ObsEdgeLift
