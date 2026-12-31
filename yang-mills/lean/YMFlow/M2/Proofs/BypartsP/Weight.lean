module

public import YMFlow.Paper.Defs.Formal
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.XU1
import YMFlow.Lib.OneStep.OneStep01

/-!
# BypartsP, helper (adapted from M1 Byparts): the weight on one link in the exponential chart

On the slice `U_X = U₀[e' := exp X]`, with the Lie field `A_X = A₀[e' := s⁻¹X]`, if the coarse links
`f` near `e'` see `Q(U_X, ω)_f = Q_f(exp(sA_X))` and `g(V)V_f = exp(sB_f)`, and the far coarse links do
not see the link `e'`, then the weight times the Haar density is
`w_V(U_X) J(X) = K₂ exp(Λ(X))`, `Λ(X) = -H_m(U_X) + Σ_h s^{2h-2} W_h(exp(sA_X)) - Y^s(A_X, B)` (the
data `W_h` of Section 9 and `torusYs`), with a constant
`K₂ ≥ 0` (Step 1 of the note: the factor of `Ξ` from the far links, `Q` deterministic near `e'`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The actions of the data on the torus, `Σ_h s^{2h-2} W_h(U)` (`h = 0`: `s^{-2}W_0`). -/
def WsumT {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (s : ℝ)
    (U : F.Fine m) : ℝ :=
  s⁻¹ ^ 2 * (W 0).onTorus U +
    ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 2) * (W h).onTorus U

/-- `Λ(X) = -H_m(U_X) + Σ_h s^{2h-2} W_h(exp(sA_X)) - Y^s(A_X, B)`. -/
def Lam {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (S : EventSetting F m hm1 c₁ χ₀ D) (H : HaarChart N) (U₀ : F.Fine m)
    (A₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m)))
    (Bc : Field (Torus (F.side (m + 1))) (Lie N)) (X : Lie N) : ℝ :=
  -F.energyAt m hm1.prev (Lib.Graphs.UX U₀ e' X) + WsumT W S.s (expField (S.s • Lib.Graphs.AX (F := F) S.s A₀ e' X)) -
    torusYs K W H S.s (Lib.Graphs.AX (F := F) S.s A₀ e' X) Bc

/-- **The weight on the slice.** -/
theorem weight_factor {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (S : EventSetting F m hm1 c₁ χ₀ D) (H : HaarChart N)
    (V : F.Coarse m) (U₀ : F.Fine m) (A₀ : Field (Torus (F.side m)) (Lie N))
    (e' : FreeT K.b (F.side m)) (Bc : Field (Torus (F.side (m + 1))) (Lie N)) {O : Set (Lie N)}
    (hO : O ⊆ ball 0 H.r) (Near : Finset (Link (Torus (F.side (m + 1)))))
    (hB : ∀ f ∈ Near, gaugeAct (S.g V) V f = expSU (S.s • Bc f))
    (hQN : ∀ X ∈ O, ∀ ω, ∀ f ∈ Near, K.Q (F.side_succ hm1) (Lib.Graphs.UX U₀ e'.1 X) ω f =
      F.Qf m hm1 (expField (S.s • Lib.Graphs.AX (F := F) S.s A₀ e'.1 X)) f)
    (hQF : ∀ X ∈ O, ∀ ω, ∀ f ∉ Near, K.Q (F.side_succ hm1) (Lib.Graphs.UX U₀ e'.1 X) ω f =
      K.Q (F.side_succ hm1) U₀ ω f)
    (hQF' : ∀ X ∈ O, ∀ f ∉ Near, F.Qf m hm1 (expField (S.s • Lib.Graphs.AX (F := F) S.s A₀ e'.1 X)) f =
      F.Qf m hm1 (expField (S.s • A₀)) f) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ X ∈ O,
      Lib.Graphs.wV S V (Lib.Graphs.UX U₀ e'.1 X) * H.J X = K₂ * Real.exp (Lam W S H U₀ A₀ e'.1 Bc X) := by
  classical
  obtain ⟨K₁, hK₁, hXi⟩ := Lib.Graphs.Xi_UX_eq S V U₀ A₀ e' Bc Near hB hQN hQF
  set β := F.βs m
  set s := S.s
  have hs : s ≠ 0 := (Lib.Graphs.s_pos S).ne'
  set Vg := gaugeAct (S.g V) V
  -- the near sum of `Y^s` and the constant far sum
  set ρN : Lie N → ℝ := fun X => ∑ f ∈ Near,
    rho (expSU (s • Bc f) * (F.Qf m hm1 (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) f)⁻¹)
  set ρF : ℝ := ∑ f ∈ Finset.univ.filter (· ∉ Near),
    rho (expSU (s • Bc f) * (F.Qf m hm1 (expField (s • A₀)) f)⁻¹)
  set CJ : ℝ := ∑ e ∈ Finset.univ.erase e', Real.log (H.J (s • A₀ e.1) / H.J 0)
  have hJ0 : 0 < H.J 0 := H.J_pos 0 (mem_ball_self H.r_pos)
  refine ⟨K₁ * H.J 0 * Real.exp (β * ρF - CJ), by positivity, fun X hX => ?_⟩
  have hJX : 0 < H.J X := H.J_pos X (hO hX)
  have hXi : F.Xi m hm1 (Lib.Graphs.UX U₀ e'.1 X) Vg = Real.exp (-(β * ρN X)) * K₁ := hXi X hX
  -- `Y^s(A_X, B)`
  set Wh : ℝ := ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
    s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X))
  have hYs : torusYs K W H s (Lib.Graphs.AX (F := F) s A₀ e'.1 X) Bc =
      β * ((W 0).onTorus (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) + ρN X + ρF) + Wh -
        (Real.log (H.J X / H.J 0) + CJ) := by
    have hsplit : (∑ f, rho (expField (s • Bc) f *
        (K.qLocal (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) f)⁻¹)) = ρN X + ρF := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Near),
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 1
      refine Finset.sum_congr rfl fun f hf => ?_
      exact congrArg (fun Q => rho (expSU (s • Bc f) * Q⁻¹)) (hQF' X hX f (Finset.mem_filter.1 hf).2)
    unfold torusYs torusPhi
    rw [Lib.Graphs.sum_logJ H hs A₀ e' X, Lib.OneStep.s_inv_sq S, hsplit]
    ring
  have hWs : WsumT W s (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) =
      β * (W 0).onTorus (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) + Wh := by
    unfold WsumT
    rw [Lib.OneStep.s_inv_sq S]
  unfold Lib.Graphs.wV Lam
  rw [hXi, hYs, hWs]
  have hlog : Real.exp (Real.log (H.J X / H.J 0)) = H.J X / H.J 0 :=
    Real.exp_log (div_pos hJX hJ0)
  have e1 : -F.energyAt m hm1.prev (Lib.Graphs.UX U₀ e'.1 X) +
      (β * (W 0).onTorus (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) + Wh) -
      (β * ((W 0).onTorus (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) + ρN X + ρF) + Wh -
        (Real.log (H.J X / H.J 0) + CJ)) =
      -F.energyAt m hm1.prev (Lib.Graphs.UX U₀ e'.1 X) + -(β * ρN X) + -(β * ρF - CJ) +
        Real.log (H.J X / H.J 0) := by ring
  rw [e1, Real.exp_add, Real.exp_add, Real.exp_add, hlog, Real.exp_neg (β * ρF - CJ)]
  field_simp

end YMFlow.M2.Proofs.BypartsP
