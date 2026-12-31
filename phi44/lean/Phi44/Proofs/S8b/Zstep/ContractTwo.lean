module

public import Phi44.Defs.S7b.ConditionalLaw

/-! # The matrix form of the Hessian contraction (paper line 2237) -/

open Finset Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- A two-slot transport is the corresponding matrix congruence. -/
public theorem zstep_contract_two {P : ℕ} [NeZero P]
    (J : Matrix (TorusSite N) (TorusSite P) ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (x y : TorusSite P) :
    contract (fun _ : Fin 2 => J) (fun zs => F (zs 0) (zs 1)) ![x, y] =
      (Jᵀ * F * J) x y := by
  unfold contract
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Equiv.sum_comp (finTwoArrowEquiv (TorusSite N)).symm]
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_comm]
  simp_rw [sum_mul]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  change F u v * (J u x * J v y) = J u x * F u v * J v y
  ring

end Phi44.Proofs
