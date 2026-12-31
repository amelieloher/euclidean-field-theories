module

public import YMFlow.Defs.Group

/-!
# YMFlow.Lib.SUChart.PF1

Shared with M4-M6 CubeProblem, moved unchanged except for the namespace and `private`
from `YMFlow.M2.Proofs.XiSpectral` (`XiSpectral/Nontriv.lean`, private there):
`exists_rho_pos`, `∃ g : SU N, 0 < ρ(g)` for `N ≥ 2` (`g = diag(-1, -1, 1, …, 1)`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

section

variable {N : ℕ}

/-- An element of `SU(N)`, `N ≥ 2`, with `ρ > 0`: `diag(-1, -1, 1, …, 1)`. -/
theorem exists_rho_pos (hN : 2 ≤ N) : ∃ g : SU N, 0 < rho g := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  set d : Fin (n + 2) → ℂ := fun i => if i.val < 2 then -1 else 1 with hd
  have hd2 : ∀ i, d i * star (d i) = 1 := by
    intro i; simp only [hd]; split_ifs <;> simp
  have hmem : Matrix.diagonal d ∈ Matrix.specialUnitaryGroup (Fin (n + 2)) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.det_diagonal]
    refine ⟨?_, ?_⟩
    · rw [← Matrix.diagonal_one]
      congr 1
      funext i
      exact hd2 i
    · rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have : ∏ i : Fin n, d i.succ.succ = 1 :=
        Finset.prod_eq_one fun i _ => by simp [hd]
      rw [this]
      simp [hd]
  refine ⟨⟨_, hmem⟩, ?_⟩
  unfold rho
  simp only [Matrix.trace_diagonal, Complex.re_sum]
  have hlt : ∑ i : Fin (n + 2), (d i).re < ∑ _i : Fin (n + 2), (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun i _ => by simp only [hd]; split_ifs <;> norm_num) ⟨0, by simp, ?_⟩
    simp [hd]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  rw [sub_pos, div_lt_one hpos]
  exact_mod_cast hlt

end

end YMFlow.Lib.SUChart
