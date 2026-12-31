module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Sums of successive differences over finite ordered sets. -/

namespace KPZ

public theorem sum_fin_succ_sub (n : ℕ) (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.last_zero, sub_self]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun i => f i.succ)
    simp only [Fin.succ_castSucc, Fin.succ_last] at h
    rw [h]
    change f (Fin.succ 0) - f 0 + (f (Fin.last (n + 1)) - f (Fin.succ 0)) = _
    ring

end KPZ
