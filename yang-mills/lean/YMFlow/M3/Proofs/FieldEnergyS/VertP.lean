module

public import YMFlow.M3.Proofs.FieldEnergyS.HessT
public import YMFlow.M3.Proofs.FieldEnergyS.VertW
public import YMFlow.Lib.Critical.RY3

/-!
# l.fieldenergy, clause 1: the vertices of `Φ` of every order `d ≥ 1` at `(U^{(t)}, Ũ^{(t)})`

`t ↦ ∂_{e_1..e_d} Φ(exp(A)Ũ^{(t)}, U^{(t)})` is near `t = 0` the action part `actionDerivZ W_0` plus finitely many coarse
terms (`phi_split`); the coarse term of `f` is `D^d R_ρ` (the library's `Rρ` at `X`) along the line `t(s_f, Ã)`, so its
coefficients are bounded by one constant (`abs_tc_rd_le`); they vanish unless every `e_r` is in the box of `f`
(`tc_phi_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

open YMFlow.Lib.Taylor

section Rho

variable (K : Construction N ε) (X : Lie N)

/-- The coarse term vanishes unless every link is in the ball of `f`. -/
theorem prod_βv_eq_zero {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) {r : Fin d}
    (hr : (((es r).1 - coarseZ K.b f.1, (es r).2) : Link ℤ) ∉ YMFlow.Lib.Taylor.XB K) :
    ∏ r, ‖YMFlow.Lib.Critical.βv K es Ys f r‖ = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  simp only [YMFlow.Lib.Critical.βv, YMFlow.Lib.Critical.βd]
  rw [rv_eq_zero _ _ _ _ hr]
  simp

theorem prod_βv_le {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (f : Link ℤ) :
    ∏ r, ‖YMFlow.Lib.Critical.βv K es Ys f r‖ ≤ ∏ r, ‖Ys r‖ := by
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => ?_
  simp only [YMFlow.Lib.Critical.βv]
  rw [Prod.norm_def, norm_zero]
  exact max_le (norm_nonneg _) (YMFlow.Lib.Critical.norm_βd_le _ _ _ _ _)

end Rho

end YMFlow.M3.Proofs.FieldEnergyS
