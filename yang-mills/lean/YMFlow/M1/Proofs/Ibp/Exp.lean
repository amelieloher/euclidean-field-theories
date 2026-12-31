module

public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Matrix.Normed
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Torus.Torus06

public section

noncomputable section

namespace YMFlow.M1.Ibp

open YMFlow

variable {N : ℕ} {R : Type}

theorem expMul_zero (A : Field R (Lie N)) (U : Field R (SU N)) :
    expMul ((0 : ℝ) • A) U = U := by
  funext e
  simp [expMul, Lib.SUChart.expSU_zero']

theorem expMul_add (A : Field R (Lie N)) (U : Field R (SU N)) (s t : ℝ) :
    expMul ((s + t) • A) U = expMul (t • A) (expMul (s • A) U) := by
  funext e
  simp [expMul, Lib.Torus.expSU_add_smul, mul_assoc]

theorem foldl_expMul_apply {j : ℕ} (As : Fin j → Field R (Lie N)) (s : Fin j → ℝ)
    (l : List (Fin j)) (V : Field R (SU N)) (e : Link R) :
    (l.foldl (fun V i => expMul (s i • As i) V) V) e =
      l.foldl (fun m i => expSU (s i • As i e) * m) (V e) := by
  induction l generalizing V with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rfl

theorem foldl_mul_right {ι G : Type} [Group G] (g : ι → G) (l : List ι) (x y : G) :
    l.foldl (fun m i => g i * m) (x * y) = l.foldl (fun m i => g i * m) x * y := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ← mul_assoc, ih]

theorem expSeq_apply {j : ℕ} (As : Fin j → Field R (Lie N)) (s : Fin j → ℝ)
    (V : Field R (SU N)) (e : Link R) :
    expSeq As s V e = (List.finRange j).foldl (fun m i => expSU (s i • As i e) * m) (V e) :=
  foldl_expMul_apply As s _ V e

theorem expSeq_cons {j : ℕ} (A : Field R (Lie N)) (As : Fin j → Field R (Lie N)) (t : ℝ)
    (s : Fin j → ℝ) (U : Field R (SU N)) :
    expSeq (Fin.cons A As : Fin (j + 1) → Field R (Lie N)) (Fin.cons t s : Fin (j + 1) → ℝ) U =
      expSeq As s (expMul (t • A) U) := by
  unfold expSeq
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
  simp

theorem expSeq_zero_len (As : Fin 0 → Field R (Lie N)) (s : Fin 0 → ℝ) (U : Field R (SU N)) :
    expSeq As s U = U := rfl

end YMFlow.M1.Ibp
