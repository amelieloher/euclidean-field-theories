module

public import YMFlow.M1.Proofs.Taylor.ActFn
public import YMFlow.M1.Proofs.Taylor.Act1
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Taylor.Taylor12

/-!
# `D²ŵ_s(0)[A, X δ_e] = s² B(A, X δ_e)` and the bound of the third derivatives (for Statement 6.5)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {L : ℕ+}

theorem map_first_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) {ι : Type*} (s : Finset ι) (v : ι → E) (u : E) :
    T ![∑ i ∈ s, v i, u] = ∑ i ∈ s, T ![v i, u] := by
  have e1 : ∀ x, T ![x, u] = (T.curryLeft x) ![u] := by
    intro x
    show T ![x, u] = T (Fin.cons x ![u])
    congr 1
  rw [e1]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => (e1 _).symm

theorem D2_first (hPR : PerRule.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (hhess : ∀ (e e' : Link ℤ) (X Y : Lie N),
      coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.hessian e e' X Y)
    (hsum : ∀ es, CoverFormSummable W.a 2 es) (s : ℝ) (A : Field (Torus L) (Lie N))
    (e : Link (Torus L)) (X : Lie N) :
    iteratedFDeriv ℝ 2 (Lib.Taylor.what W.a L s) 0 ![A, atLink e X] =
      s ^ 2 * Bf (perKern L L W.kernel) A (atLink e X) := by
  conv_lhs => rw [Lib.Misc.field_eq_sum_atLink A]
  rw [map_first_sum, Bf_atLink, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [hess_what hPR W hhess hsum]

end YMFlow.M1.Taylor
