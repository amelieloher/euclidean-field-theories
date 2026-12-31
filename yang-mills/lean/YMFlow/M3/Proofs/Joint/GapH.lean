module

public import YMFlow.M3.Proofs.Joint.GapB
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Laplace.Laplace05
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Ward.RL2

/-!
# x.joint, helper: clause (6), the Hessian of l.criticalfield (i)

`𝒦_f + Q'*Q'` at `t⁰` is the second derivative `hessExpZ K W0 1 0` of `Φ(·, 1)` at the fine field `1` in the
coordinates `exp(A)` (clause (1) at the fine labels, at `t = 0`: `U^{(0)} = 1`, `Υ = 1`), so the lower bound
`HessGe` of l.criticalfield (i) (with `V = 1`, `A₀ = 0`) gives `c‖A‖² ≤ ⟨A,(𝒦_f + Q'*Q')A⟩` for every
Lie-valued `A` of finite support which vanishes on the tree `𝒯`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ}

open scoped Classical in
/-- The gap constant: `HessGe (hessExpZ K W0 1 0) c` for `W0 = W_{∞,0}` (l.criticalfield (i), `V = 1`,
`A₀ = 0`). -/
theorem exists_hessGe (K : Construction N ε) (hC : M2.CriticalField.Stmt N ε K) (q : ℕ) (hq : 1 ≤ q)
    (Fd : M2.PertFlow K q) : ∃ cg : ℝ, 0 < cg ∧ M2.HessGe (hessExpZ K (Fd.Winf 0) 1 0) cg := by
  obtain ⟨-, h⟩ := hC
  obtain ⟨c₀, hc₀, -, h2⟩ := h q hq Fd
  obtain ⟨s, hs, h3⟩ := h2 c₀ hc₀ le_rfl
  obtain ⟨⟨cH, hcH, hV, -⟩, -, -⟩ := h3 s hs le_rfl
  have hN : 1 ≤ N := by have := K.two_le_N; omega
  obtain ⟨-, -, -, h4, -⟩ := hV 1 fun f => by
    rw [Pi.one_apply, YMFlow.Lib.Critical.absSU_one hN]
    exact hs.le
  exact ⟨cH, hcH, h4 0 (fun _ _ => rfl) fun e => by simp; positivity⟩

end YMFlow.M3.Proofs.Joint
