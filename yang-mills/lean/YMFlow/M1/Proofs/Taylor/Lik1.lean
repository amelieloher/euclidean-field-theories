module

public import YMFlow.M1.Proofs.Taylor.PhiDeriv
public import YMFlow.Lib.Misc.Misc11

/-!
# Algebra of the likelihood (for Statement 6.5)

`ρ(V Q⁻¹) = (2N)⁻¹ Σ_{st} |V_{st} - Q_{st}|²` for `V, Q ∈ SU(N)`, `|X|² = N⁻¹ Σ_{st} |X_{st}|²` on the Lie
algebra, and the real components `phi` of `Ψ_i`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ}

/-- `Σ_j (compL j z)² = Σ_{st} |z_{st}|²`. -/
theorem sum_compL_sq (z : Fin N → Fin N → ℂ) :
    ∑ j : Lib.Misc.Idx N, (compL N j z) ^ 2 = ∑ s, ∑ t, ‖z s t‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
  simp [compL]
  ring

end YMFlow.M1.Taylor
