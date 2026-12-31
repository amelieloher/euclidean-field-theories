module

public import YMFlow.M1.Proofs.Taylor.Lik3
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Proofs.Taylor.Haar
public import YMFlow.M1.Proofs.Taylor.ActFn
import YMFlow.Lib.Haar.Haar01

/-!
# `Y^s - Y₀ = act - haar + Σ_f lik_f` (for Statement 6.5)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The action term `s⁻² W^Λ(exp(sA')) - ½ B(A', A')`. -/
def actG (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (Kc : Link ℤ → Link ℤ → ℝ) (L : ℕ+) (s : ℝ)
    (A' : Field (Torus L) (Lie N)) : ℝ :=
  s⁻¹ ^ 2 * torusSum a (expField (s • A')) - Bf (perKern L L Kc) A' A' / 2

/-- `Y^s - Y₀` as a sum of the action, Haar and likelihood terms. -/
theorem Ys_sub_Y0 (hSU : Facts.SU.Stmt N) (hED : Facts.Calc.ExpDerivStmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (H : HaarChart N)
    {s : ℝ} (hs : s ≠ 0)
    (hW : ∀ U, F.Wt m hm1.prev U = torusSum (F.Wterm m hm1.prev) U)
    (A' : Field (Torus (F.side m)) (Lie N)) (B' : Field (Torus (F.side (m + 1))) (Lie N)) :
    F.Ys m hm1 H s A' B' - F.Y0 m hm1 A' B' =
      actG (F.Wterm m hm1.prev) (F.Kt m hm1.prev) (F.side m) s A' - haarF H K.b (F.side m) s A' +
        ∑ f, likFun K f.2 s (Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (A', B' f)) := by
  have hlik : ∀ f, likFun K f.2 s (Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (A', B' f)) =
      s⁻¹ ^ 2 * rho (expSU (s • B' f) * (F.Qf m hm1 (expField (s • A')) f)⁻¹) -
        ‖B' f - F.TbarT m hm1 A' f‖ ^ 2 / 2 := fun f =>
    (lik_eq hSU hED hEB F m hm1 hs A' (B' f) f).symm
  simp only [hlik]
  unfold Flow.Ys Flow.Y0 Flow.Phi actG haarF Lib.Haar.hf Bf
  rw [hW, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, mul_add]
  have e1 : ∀ f, expField (s • B') f = expSU (s • B' f) := fun f => rfl
  simp only [e1]
  ring

end YMFlow.M1.Taylor
