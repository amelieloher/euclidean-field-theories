module

public import YMFlow.M1.Defs.GaussStep
import YMFlow.Lib.SUChart.SUChart01

/-!
# `T̄` on real fields as a kernel (helper of Fluctuation)

The finite set of fine links read by `T̄` at a coarse link, the kernel representation
`T̄A(f) = Σ_e T̄(f,e) A_e`, the covariance under `ℤ⁴` translations, the range and the bounds, and
the gradient property on real fields (from `Construction.Tbar_grad`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-! ## Covariance under translations -/

/-! ## Range and bounds -/

/-! ## The gradient property on real fields -/

/-- `T̄∇φ = ∇(φ(b·))` for real `φ` (Axiom a.average(iv), from the Lie version). -/
theorem tb_grad {N : ℕ} {ε : ℝ} (K : Construction N ε) (φ : Pt ℤ → ℝ) :
    K.params.Tb (grad φ) = grad fun y => φ (coarseZ K.params.b y) := by
  obtain ⟨X, hX⟩ := Lib.SUChart.lie_nontrivial K.two_le_N
  have h := K.Tbar_grad fun x => φ x • X
  funext f
  have h1 : grad (fun x => φ x • X) = fun e => grad φ e • X := by
    funext e; simp [grad, sub_smul]
  have h2 := congrFun h f
  rw [h1, ← TbarM_eq_Tbar, TbarM_smul] at h2
  have h3 : (grad fun y => (fun x => φ x • X) (coarseZ K.b y)) f =
      (grad fun y => φ (coarseZ K.b y)) f • X := by simp [grad, sub_smul]
  rw [h3] at h2
  exact smul_left_injective ℝ hX h2

end YMFlow.M1.Fluctuation
