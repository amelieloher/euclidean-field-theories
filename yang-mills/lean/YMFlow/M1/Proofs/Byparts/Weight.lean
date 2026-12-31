module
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
# Byparts, helper: the weight on one link in the exponential chart

On the slice `U_X = U₀[e' := exp X]`, with the Lie field `A_X = A₀[e' := s⁻¹X]`, if the coarse links
`f` near `e'` see `Q(U_X, ω)_f = Q_f(exp(sA_X))` and `g(V)V_f = exp(sB_f)`, and the far coarse links do
not see the link `e'`, then the weight times the Haar density is
`w_V(U_X) J(X) = K₂ exp(Λ(X))`, `Λ(X) = -H_m(U_X) + β W̃(exp(sA_X)) - Y^s(A_X, B)`, with a constant
`K₂ ≥ 0` (Step 1 of the note: the factor of `Ξ` from the far links, `Q` deterministic near `e'`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- `Λ(X) = -H_m(U_X) + β W̃(exp(sA_X)) - Y^s(A_X, B)`. -/
def Lam (S : EventSetting F m hm1 c₁ χ₀ D) (H : HaarChart N) (U₀ : F.Fine m)
    (A₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m)))
    (Bc : Field (Torus (F.side (m + 1))) (Lie N)) (X : Lie N) : ℝ :=
  -F.energyAt m hm1.prev (Lib.Graphs.UX U₀ e' X) +
    F.βs m * F.Wt m hm1.prev (expField (S.s • Lib.Graphs.AX (F := F) S.s A₀ e' X)) -
    F.Ys m hm1 H S.s (Lib.Graphs.AX (F := F) S.s A₀ e' X) Bc

/-- **The weight on the slice.** -/
theorem weight_factor (S : EventSetting F m hm1 c₁ χ₀ D) (H : HaarChart N)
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
      Lib.Graphs.wV S V (Lib.Graphs.UX U₀ e'.1 X) * H.J X = K₂ * Real.exp (Lam S H U₀ A₀ e'.1 Bc X) := by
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
  have hYs : F.Ys m hm1 H s (Lib.Graphs.AX (F := F) s A₀ e'.1 X) Bc =
      β * (F.Wt m hm1.prev (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) + ρN X + ρF) -
        (Real.log (H.J X / H.J 0) + CJ) := by
    unfold Flow.Ys Flow.Phi
    rw [Lib.Graphs.sum_logJ H hs A₀ e' X, Lib.OneStep.s_inv_sq S]
    congr 2
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Near),
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 1
    refine Finset.sum_congr rfl fun f hf => ?_
    simp only [expField, Pi.smul_apply]
    rw [hQF' X hX f (Finset.mem_filter.1 hf).2]
  unfold Lib.Graphs.wV Lam
  rw [hXi, hYs]
  have hlog : Real.exp (Real.log (H.J X / H.J 0)) = H.J X / H.J 0 :=
    Real.exp_log (div_pos hJX hJ0)
  have e1 : -F.energyAt m hm1.prev (Lib.Graphs.UX U₀ e'.1 X) +
      β * F.Wt m hm1.prev (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) -
      (β * (F.Wt m hm1.prev (expField (s • Lib.Graphs.AX (F := F) s A₀ e'.1 X)) + ρN X + ρF) -
        (Real.log (H.J X / H.J 0) + CJ)) =
      -F.energyAt m hm1.prev (Lib.Graphs.UX U₀ e'.1 X) + -(β * ρN X) + -(β * ρF - CJ) +
        Real.log (H.J X / H.J 0) := by ring
  rw [e1, Real.exp_add, Real.exp_add, Real.exp_add, hlog, Real.exp_neg (β * ρF - CJ)]
  field_simp

end YMFlow.M1.Byparts
