module

public import YMFlow.M2.Proofs.BypartsP.DeltaE
public import YMFlow.M2.Proofs.BypartsP.Weight
public import YMFlow.M2.Proofs.BypartsP.SliceMain
public import YMFlow.M2.Proofs.BypartsP.WeightHyp
public import YMFlow.M2.Proofs.BypartsP.Ident
public import YMFlow.M1.Statements.Energy
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.Heat
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Paper.Defs.S8Heat
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.M1.Statements.Step
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Event
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor16
import YMFlow.Lib.Taylor.Taylor26
import YMFlow.Lib.Taylor.Taylor38

/-!
# BypartsP, helper: the logarithm of the weight on the slice

`Λ(X) = -H(U_X) + Σ_h s^{2h-2}W_h(exp(sA_X)) - Y^s(A_X,B)` splits as
`-(H-S)(U_X) - (S(U_X) - S(V_X)) - (S - S̄)(V_X) - 𝓡(A_X) - Y^s(A_X,B)` with `V_X = exp(sA_X)`, since
`S̄(exp(sA)) = Σ_h β^{1-h}W_h(exp(sA)) + 𝓡(A)` and `β^{1-h} = s^{2h-2}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow Metric

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

theorem s_eq (S : EventSetting F m hm1 c₁ χ₀ D) : S.s = F.βs m ^ (-(1 : ℝ) / 2) := by
  unfold EventSetting.s; congr 1; ring

theorem s_pow_eq (S : EventSetting F m hm1 c₁ χ₀ D) (h : ℕ) (hh : 1 ≤ h) :
    S.s ^ (2 * h - 2) = F.βs m ^ ((1 : ℝ) - h) := by
  have hb : 0 < F.βs m := by linarith [Lib.Misc.three_le_beta hm1.prev]
  unfold EventSetting.s
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  congr 1
  push_cast [Nat.cast_sub (show 2 ≤ 2 * h by omega)]
  ring

/-- `Σ_h s^{2h-2} W_h = Σ_h β^{1-h} W_h`. -/
theorem WsumT_eq (W : Fin (q + 1) → LocalAction N c Cj) (S : EventSetting F m hm1 c₁ χ₀ D)
    (U : F.Fine m) :
    WsumT W S.s U = ∑ h : Fin (q + 1), F.βs m ^ ((1 : ℝ) - h) * (W h).onTorus U := by
  unfold WsumT
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : Fin (q + 1) => 1 ≤ (h : ℕ))]
  have h0 : Finset.univ.filter (fun h : Fin (q + 1) => ¬ 1 ≤ (h : ℕ)) = {0} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_le,
      Nat.lt_one_iff]
    exact ⟨fun h' => Fin.ext h', fun h' => by rw [h']; rfl⟩
  rw [h0, Finset.sum_singleton, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun h hh => ?_
    rw [s_pow_eq S h (Finset.mem_filter.1 hh).2]
  · rw [Lib.OneStep.s_inv_sq]; simp

/-- The field `exp(sA_X)` is `exp(sA₀)` with the value `exp X` at `e'`. -/
theorem expField_AX (S : EventSetting F m hm1 c₁ χ₀ D) (A₀ : Field (Torus (F.side m)) (Lie N))
    (e' : Link (Torus (F.side m))) (X : Lie N) :
    expField (S.s • Lib.Graphs.AX (F := F) S.s A₀ e' X) =
      Function.update (expField (S.s • A₀)) e' (expSU X) := by
  have hs := (Lib.Graphs.s_pos S).ne'
  funext g
  by_cases hg : g = e'
  · subst hg; simp [expField, Lib.Graphs.AX, smul_smul, mul_inv_cancel₀ hs]
  · simp [expField, Lib.Graphs.AX, Function.update_of_ne hg]

/-- **The splitting of the logarithm of the weight.** -/
theorem lam_split (W : Fin (q + 1) → LocalAction N c Cj) (S : EventSetting F m hm1 c₁ χ₀ D)
    (H : HaarChart N) (U₀ : F.Fine m) (A₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m)))
    (Bc : Field (Torus (F.side (m + 1))) (Lie N)) (X : Lie N) :
    Lam W S H U₀ A₀ e' Bc X =
      -SmoothEnergy.gap F m hm1.prev (Lib.Graphs.UX U₀ e' X) -
        (F.S m hm1.prev (Lib.Graphs.UX U₀ e' X) - F.S m hm1.prev (Function.update (expField (S.s • A₀)) e' (expSU X))) -
        (F.S m hm1.prev (Function.update (expField (S.s • A₀)) e' (expSU X)) -
          F.Sbar m hm1.prev (Function.update (expField (S.s • A₀)) e' (expSU X))) -
        remainderR F m hm1.prev W (Lib.Graphs.AX (F := F) S.s A₀ e' X) -
        torusYs K W H S.s (Lib.Graphs.AX (F := F) S.s A₀ e' X) Bc := by
  unfold Lam remainderR SmoothEnergy.gap
  rw [WsumT_eq, ← s_eq S, expField_AX]
  ring

/-- The field `A_{X'}` near `X`. -/
theorem AX_shift (s : ℝ) (A₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m)))
    (X X' : Lie N) :
    Lib.Graphs.AX (F := F) s A₀ e' X' = Lib.Graphs.AX (F := F) s A₀ e' X + atLink e' (s⁻¹ • (X' - X)) := by
  funext g
  by_cases hg : g = e'
  · subst hg; simp [Lib.Graphs.AX, atLink, smul_sub]
  · simp [Lib.Graphs.AX, atLink, Function.update_of_ne hg, Pi.single_eq_of_ne hg]

/-- The derivative of `X ↦ G(A_X)` from the coordinate derivative at `e'`. -/
theorem hasFDerivAt_comp_AX {s : ℝ} (A₀ : Field (Torus (F.side m)) (Lie N))
    (e' : Link (Torus (F.side m))) (X : Lie N) {G : Field (Torus (F.side m)) (Lie N) → ℝ}
    {L : Lie N →L[ℝ] ℝ} (hL : HasFDerivAt (fun Y => G (Lib.Graphs.AX (F := F) s A₀ e' X + atLink e' Y)) L 0) :
    HasFDerivAt (fun X' => G (Lib.Graphs.AX (F := F) s A₀ e' X')) (s⁻¹ • L) X := by
  have hin : HasFDerivAt (fun X' : Lie N => s⁻¹ • (X' - X)) (s⁻¹ • ContinuousLinearMap.id ℝ (Lie N)) X :=
    ((hasFDerivAt_id X).sub_const X).const_smul s⁻¹
  have hL' : HasFDerivAt (fun Y => G (Lib.Graphs.AX (F := F) s A₀ e' X + atLink e' Y)) L (s⁻¹ • (X - X)) := by
    rwa [sub_self, smul_zero]
  have hc := hL'.comp X hin
  have e : (fun X' => G (Lib.Graphs.AX (F := F) s A₀ e' X')) =
      (fun Y => G (Lib.Graphs.AX (F := F) s A₀ e' X + atLink e' Y)) ∘ fun X' : Lie N => s⁻¹ • (X' - X) := by
    funext X'; simp only [Function.comp]; rw [AX_shift s]
  rw [e]
  refine hc.congr_fderiv ?_
  ext v
  simp

/-- `Y^s` is `C¹` in `(A,B)` on a ball of radius `r/s`. -/
theorem ys_contDiffAt (K : Construction N ε) (H : HaarChart N) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ (W : Fin (q + 1) → LocalAction N c Cj) (Lf Lc : ℕ+), (Lf : ℕ) = K.b * Lc →
      ∀ (P : Lib.Taylor.EF N Lf Lc) (s : ℝ), 0 < s → s * ‖P‖ < r →
      ContDiffAt ℝ 1 (fun Q : Lib.Taylor.EF N Lf Lc => torusYs K W H s Q.1 Q.2) P := by
  obtain ⟨r, hr, Λ, -, hg⟩ := Lib.Taylor.good_all (Cj := Cj) K H hc 1
  refine ⟨r, hr, fun W Lf Lc hb P s hs hP => ?_⟩
  have e' : Link (Torus Lf) := ((0 : Pt (Torus Lf)), (0 : Dir))
  have hsP : ‖s • P‖ < r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; exact hP
  have hl : ContDiffAt ℝ 1 (fun Q : Lib.Taylor.EF N Lf Lc => s • Q) P := (contDiff_const_smul s).contDiffAt
  have h1 : ∀ {G : Lib.Taylor.EF N Lf Lc → ℝ}, Lib.Taylor.Good G r 1 (Lib.Taylor.iotaE Lc e') Λ →
      ContDiffAt ℝ 1 (fun Q => G (s • Q)) P := fun g => by
    have h := g.smooth _ hsP
    simp only [Nat.cast_one] at h
    exact h.comp P hl
  have heq : (fun Q : Lib.Taylor.EF N Lf Lc => torusYs K W H s Q.1 Q.2) = fun Q => s⁻¹ ^ 2 * Lib.Taylor.FPhi K (W 0) (s • Q) +
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        s ^ (2 * (h : ℕ) - 2) * Lib.Taylor.FW (W h) (s • Q) - Lib.Taylor.FJ K.b H (s • Q) := by
    funext Q; exact Lib.Taylor.ys_eq K W H s Q.1 Q.2
  rw [heq]
  exact ((contDiffAt_const.mul (h1 (hg (W 0) Lf Lc hb e').1)).add (ContDiffAt.sum fun h _ =>
    contDiffAt_const.mul (h1 (hg (W h) Lf Lc hb e').2.1))).sub (h1 (hg (W 0) Lf Lc hb e').2.2)

/-- The function `Y` of the statement: `Σ_{1≤j≤n} s^j Y_j(A,B) + 𝓡(A)`. -/
def Yfun (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ) (s : ℝ) (hm : F.Def m)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) (A : Field (Torus (F.side m)) (Lie N)) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, s ^ j * torusYj K W H j A B + remainderR F m hm W A

theorem contDiff_Yfun (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ)
    (s : ℝ) (hm1 : F.Def (m + 1)) (hRs : ContDiff ℝ 1 (remainderR F m hm1.prev W))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) : ContDiff ℝ 1 (Yfun W H n s hm1.prev B) :=
  (ContDiff.sum fun j _ => contDiff_const.mul ((Lib.Taylor.contDiff_Yj K H hc W (F.side_succ hm1) j B).of_le
    le_top)).add hRs

theorem norm_AX_le (S : EventSetting F m hm1 c₁ χ₀ D) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) (U : F.Fine m)
    {e' : Link (Torus (F.side m))} (hK : Lib.Graphs.K0 S U e' ≠ 0) {X : Lie N} {k : ℝ} (hk : 2 ≤ k)
    (hX : ‖X‖ ≤ k * (S.s * Lib.Misc.L7 S)) : ‖Lib.Graphs.AX (F := F) S.s (Lib.Misc.Ahat S U) e' X‖ ≤ k * Lib.Misc.L7 S := by
  have hs := Lib.Graphs.s_pos S
  have h7 := Lib.Graphs.L7_pos S hL
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun e => ?_
  by_cases hne : e = e'
  · subst hne
    simp only [Lib.Graphs.AX, Function.update_self, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
    rw [inv_mul_le_iff₀ hs]; linarith
  · simp only [Lib.Graphs.AX, Function.update_of_ne hne]
    nlinarith [Lib.Graphs.norm_Ahat_lt_of_K0 S hχ hL hK e hne]

end YMFlow.M2.Proofs.BypartsP
