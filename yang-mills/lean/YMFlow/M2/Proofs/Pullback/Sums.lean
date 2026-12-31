module

public import YMFlow.M1.Defs.Forms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# x.pullback: sums over the lattice

Sums of products over `Fin l → β` in `ℝ≥0∞`, the finiteness of `Σ_x e^{-κ|x|}`, the uniform bounds of
`Σ_e |J(f,e)|(1+2|f-be|)^D` in either variable, and the diameter of `e_1,…,e_l` against that of
`f_1,…,f_l`. The lemmas `tsum_pi_prod`, `natAbs_le_pdist`, `sum_natAbs_le`, `tsum_int_exp_ne_top`,
`tsum_pt_exp_ne_top`, `tsum_link_eq`, `tsum_coarse_le`, `pdist_triangle`, `pdist_comm` and `pow_le_exp`
are copied from M1 `Proofs/Scaling/{Sums,Kernel,Grow}.lean`.
-/

public section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Pullback

open YMFlow

/-- `1 + Σ x_s ≤ ∏ (1 + x_s)` for `x ≥ 0`. -/
theorem one_add_sum_le_prod : ∀ {l : ℕ} (x : Fin l → ℝ), (∀ s, 0 ≤ x s) →
    1 + ∑ s, x s ≤ ∏ s, (1 + x s)
  | 0, _, _ => by simp
  | l + 1, x, hx => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have ih := one_add_sum_le_prod (fun s => x s.succ) fun s => hx s.succ
    have h0 := hx 0
    have hS : 0 ≤ ∑ s : Fin l, x s.succ := Finset.sum_nonneg fun s _ => hx s.succ
    nlinarith

end YMFlow.M2.Proofs.Pullback
