module

public import YMFlow.M3.Proofs.Graphs.Jet
public import YMFlow.Lib.Graphs.RAA2

/-!
# x.graphs, stage 2c: the step operators of a weighted walk and their resolvent
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow
open scoped ContDiff ENNReal

variable {N : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : Type} [CommRing R]

variable [Nontrivial V] [CompleteSpace V]

/-! ## The resolvent -/

theorem RA_eq_right (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) (A : AF R N) :
    RA W ρ U A = 1 + RA W ρ U A * TA W ρ U A := by
  have h := Ring.inverse_mul_cancel _ (isUnit_one_sub_TA W ρ U A)
  rw [mul_sub, mul_one, sub_eq_iff_eq_add] at h
  exact h

end YMFlow.M3.Proofs.Graphs
