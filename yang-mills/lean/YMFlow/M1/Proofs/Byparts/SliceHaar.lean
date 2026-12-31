module

public import YMFlow.M1.Proofs.Byparts.SliceAux
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.Dual
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc09

/-!
# Byparts, helper: integration by parts on one link, against Haar measure

For a link `e'` of `bY` and `U` one on the tree:
`|∫ w_V(U[e' := W]) Φ(U[e' := W]) dW| ≤ ∫ w_V(U[e' := W]) G(U[e' := W]) dW`
(Steps 1 and 2 of the note), from `sliceX` in the chart `W = exp X`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem PhiI_UX (hc : LogRadius N c₁) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hL : 0 < Real.log (F.βs m)) {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) (U : F.Fine m) {e' : Link (Torus (F.side m))}
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') (v : Lie N) {X : Lie N} (hX : ‖X‖ < c₁) :
    PhiI S g B e' v (Lib.Graphs.UX U e' X) = Lib.Graphs.K0 S U e' * (χ₀ (‖X‖ / (S.s * Lib.Misc.L7 S)) *
      (g (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X) * inner ℝ (Pf F m hm1 (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X) B e') v -
        S.s * fderiv ℝ (fun X' => g (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X')) X v)) := by
  unfold PhiI
  rw [Lib.Graphs.chiHat_UX S hc habs hL U he' hX, Lib.Graphs.Ahat_UX S hc habs U he' hX,
    Lib.Graphs.inner_coordGrad_AX hg (Lib.Graphs.s_pos S).ne']
  ring

/-- The integrand in the chart is `Θ`. -/
theorem chart_PhiI (hc : LogRadius N c₁) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N)
    (hr : 3 * (S.s * Lib.Misc.L7 S) < H.r) (hrc : 3 * (S.s * Lib.Misc.L7 S) < c₁) {Cχ : ℝ}
    (hcut : Lib.Graphs.CutData (N := N) χ₀ Cχ (S.s * Lib.Misc.L7 S)) (V : F.Coarse m)
    {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) (U : F.Fine m) {e' : Link (Torus (F.side m))}
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') (v : Lie N) {Λ : Lie N → ℝ} {K₂ : ℝ}
    (hw : ∀ X ∈ ball (0 : Lie N) (3 * (S.s * Lib.Misc.L7 S)),
      Lib.Graphs.wV S V (Lib.Graphs.UX U e' X) * H.J X = K₂ * Real.exp (Λ X))
    (X : Lie N) (hX : X ∈ ball (0 : Lie N) H.r) :
    Lib.Graphs.K0 S U e' * (χ₀ (‖X‖ / (S.s * Lib.Misc.L7 S)) *
      ((g (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X) *
          inner ℝ (Pf F m hm1 (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X) B e') v -
        S.s * fderiv ℝ (fun X' => g (Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X')) X v) *
        (K₂ * Real.exp (Λ X)))) =
      Lib.Graphs.wV S V (Function.update U e' (expSU X)) * PhiI S g B e' v (Function.update U e' (expSU X)) *
        H.J X := by
  set σ := S.s * Lib.Misc.L7 S
  by_cases hX3 : ‖X‖ < 3 * σ
  · rw [← Lib.Graphs.UX, PhiI_UX S hc habs hL hg B U he' v (by linarith),
      ← hw X (by rwa [mem_ball_zero_iff])]
    ring
  · have h2 : 2 * σ < ‖X‖ := by
      have := Lib.Graphs.L7_pos S hL; have := Lib.Graphs.s_pos S; nlinarith
    have hk : χ₀ (‖X‖ / σ) = 0 := hcut.2.1 X h2.le
    have hσ : 0 < σ := mul_pos (Lib.Graphs.s_pos S) (Lib.Graphs.L7_pos S hL)
    have h0 := (Lib.Graphs.chiHat_UX_eq_zero S hc hχ hL hbig H (by show 2 * σ < H.r; linarith) U he' hX h2).1
    rw [← Lib.Graphs.UX]
    simp [PhiI, hk, h0]

end YMFlow.M1.Byparts
