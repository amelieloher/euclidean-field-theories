module

public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Proofs.Normal.WFinal2
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.Torus.Torus13

public section

namespace YMFlow.M1.Normal

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
      _root_.YMFlow.Facts.LaplacianStmt) →
    (_root_.YMFlow.Base.Stmt N ε K) → _root_.YMFlow.Normal.Stmt N ε K := by
  intro N ε K _ _
  have hb := const_bounds K
  obtain ⟨Bj, CW, hCW⟩ := Lib.OneStep.exists_canonLT (N := N) K.c K.c_pos
  have h0 : ∀ k, curlKern.symbolK k = symbolK0 k := fun k => by
    ext i i'; exact Lib.Torus.symbolK_curl_eq k i i'
  refine ⟨hb.1, hb.2, fun j => 2 * Real.exp K.c * max (K.Cj j) (Bj j), fun j => ?_, ?_⟩
  · have := K.Cj_pos j
    have h1 : 0 < max (K.Cj j) (Bj j) := lt_of_lt_of_le this (le_max_left _ _)
    positivity
  · intro F m hm
    cases m with
    | zero =>
      obtain ⟨d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := case_zero K F hm Bj CW hCW
        (fun j => 2 * Real.exp K.c * max (K.Cj j) (Bj j))
        (fun j => by
          have := Real.exp_pos K.c
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      exact ⟨d, h1, h2, h3, h4, h5, h6, h7, h8, fun _ => h9⟩
    | succ m =>
      obtain ⟨d, h1, h2, h3, h4, h5, h6, h7, h8⟩ := case_succ K F m hm
        (fun j => 2 * Real.exp K.c * max (K.Cj j) (Bj j))
        (fun j => by
          have := Real.exp_pos K.c
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) h0
      exact ⟨d, h1, h2, h3, h4, h5, h6, h7, h8, fun h => absurd h (Nat.succ_ne_zero m)⟩

end YMFlow.M1.Normal
