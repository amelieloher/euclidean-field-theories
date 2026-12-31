module

public import YMFlow.M2.Proofs.TorusMoment.ZEBound
public import YMFlow.M2.Proofs.TorusMoment.TorW
public import YMFlow.M2.Proofs.TorusMoment.Abar
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Paper.Defs.HS
public import YMFlow.Defs.Admissible
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import YMFlow.Defs.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep10
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Resolvent.Resolvent09
import YMFlow.Lib.Taylor.Taylor30
import YMFlow.Lib.Taylor.Taylor36
import YMFlow.Lib.Taylor.Taylor38
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus11
import YMFlow.Lib.Torus.Torus13

/-!
# `S̄_m` on `ℤ⁴`: the terms, their sum and the scalar kernel

The terms `inl` are `β_m a'_Y ∘ θ_x` with `a' = normLT W₀` (`W₀` the canonical Wilson terms for `m = 0`,
the chosen `W` otherwise), the terms `inr` the `E_X`. The sum of the second derivatives is
`(β_m K' + K^E)(e,e') ⟨X,Y⟩`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The local terms of `W̃_m`, with the cubic bound of their symbol. -/
theorem wpart (hN : 2 ≤ N) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    ∃ (Bj : ℕ → ℝ) (W : LocalTerms N K.c Bj) (Cw : ℝ), F.Wterm m hm = W.a ∧
      ∀ k, mnorm (W.kernel.symbolK k - symbolK0 k) ≤ Cw * ‖k‖ ^ 3 := by
  cases m with
  | zero =>
    obtain ⟨Bj, Wc, hWc⟩ := Lib.OneStep.exists_canonLT (N := N) K.c K.c_pos
    refine ⟨_, Lib.OneStep.normLT Wc, 0, ?_, fun k => ?_⟩
    · show normalizeFamily canonicalWilsonTerm = _
      rw [Lib.OneStep.normLT_a, hWc]
    · rw [Lib.Taylor.kernel_normalize]
      refine Lib.Torus.symbol_bound_pointAvg Wc.kernel (Lib.Resolvent.kernel_transInv Wc) (Lib.Torus.kernel_row_summable Wc)
        Lib.Torus.symbolK_curl 0 (fun k => ?_) k
      rw [Lib.OneStep.kernel_canon hN Wc hWc, Lib.Torus.symbolK_curl, sub_self]
      simp [mnorm]
  | succ m =>
    refine ⟨_, Lib.OneStep.normLT (F.data m hm).W, K.C, rfl, fun k => ?_⟩
    rw [Lib.Taylor.kernel_normalize]
    exact Lib.Torus.symbol_bound_pointAvg _ (Lib.Resolvent.kernel_transInv _) (Lib.Torus.kernel_row_summable _) Lib.Torus.symbolK_curl K.C
      (F.data m hm).W_second.2 k

theorem sbarTerm_inl (F : Flow K) (m : ℕ) (hm : F.Def m) {Bj : ℕ → ℝ} (W : LocalTerms N K.c Bj)
    (hW : F.Wterm m hm = W.a) (t : Pt ℤ × Finset (Link ℤ)) :
    F.sbarTerm m hm 1 (Sum.inl t) = fun A => F.βs m * W.a t.2 (translate t.1 (expField A)) := by
  funext A
  simp only [Flow.sbarTerm, one_smul, hW]

/-- The factor `(384 |X| P⁴)⁻¹`. -/
def κR (F : Flow K) (m : ℕ) (X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) : ℝ :=
  ((Fintype.card PointSym : ℝ) * X.1.card * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹

theorem sbarTerm_inr (F : Flow K) (m : ℕ) (hm : F.Def m)
    (q : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
      (Link (Torus (F.side m)) × Pt ℤ)) :
    F.sbarTerm m hm 1 (Sum.inr q) =
      eTerm (F.adm m hm) (κR F m q.1.2) q.1.2.1 q.1.1 q.2.1 q.2.2 := by
  obtain ⟨⟨σ, X⟩, e₀, y⟩ := q
  funext A
  simp only [Flow.sbarTerm, one_smul, eTerm, κR]

/-- The kernel of the `E` terms. -/
def kEtot (F : Flow K) (m : ℕ) (hm : F.Def m) (l l' : Link ℤ) : ℝ :=
  ∑' q, kq (F.adm m hm) (fun X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X} => X.1)
    (κR F m) q l l'

theorem dirDeriv_inr (F : Flow K) (m : ℕ) (hm : F.Def m)
    (q : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
      (Link (Torus (F.side m)) × Pt ℤ)) (e e' : Link ℤ) (X Y : Lie N) :
    dirDeriv (F.sbarTerm m hm 1 (Sum.inr q)) 0 ![e, e'] ![X, Y] =
      kq (F.adm m hm) (fun X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X} => X.1)
        (κR F m) q e e' * inner ℝ X Y := by
  rw [sbarTerm_inr]
  exact dirDeriv_eTerm _ _ _ _ _ _ _ _ _ _

theorem smoothSlices_sbar (F : Flow K) (m : ℕ) (hm : F.Def m) {Bj : ℕ → ℝ} (W : LocalTerms N K.c Bj)
    (hW : F.Wterm m hm = W.a) (i : F.SbarIdx m) : SmoothSlicesAt 2 (F.sbarTerm m hm 1 i) 0 := by
  cases i with
  | inl t => rw [sbarTerm_inl F m hm W hW]; exact Lib.Taylor.smoothSlicesAt_wterm W _ t.1 t.2
  | inr q => rw [sbarTerm_inr]; exact smoothSlicesAt_eTerm _ _ _ _ _ _

theorem summable_sbar (F : Flow K) (m : ℕ) (hm : F.Def m) {Bj : ℕ → ℝ} (W : LocalTerms N K.c Bj)
    (hW : F.Wterm m hm = W.a) (e e' : Link ℤ) (X Y : Lie N) :
    Summable fun i => |dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y]| := by
  refine Summable.sum _ ?_ ?_
  · have h := Lib.Taylor.summable_wterm W (F.βs m) e e' X Y
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, sbarTerm_inl F m hm W hW]
  · refine summable_of_kq (F.adm m hm)
      (fun X : {X : Finset (Link (Torus (F.side m))) // F.Retained m X} => X.1) (κR F m) e e' _
      fun q hq => ?_
    intro h
    apply hq
    simp only [Function.comp_apply, dirDeriv_inr, h, zero_mul, abs_zero]

/-- The total kernel `β_m K' + K^E`. -/
def sTot (F : Flow K) (m : ℕ) (hm : F.Def m) {Bj : ℕ → ℝ} (W : LocalTerms N K.c Bj) : Kern :=
  fun l l' => F.βs m * W.kernel l l' + kEtot F m hm l l'

theorem tsum_sbar (F : Flow K) (m : ℕ) (hm : F.Def m) {Bj : ℕ → ℝ} (W : LocalTerms N K.c Bj)
    (hW : F.Wterm m hm = W.a) (e e' : Link ℤ) (X Y : Lie N) :
    ∑' i, dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y] = sTot F m hm W e e' * inner ℝ X Y := by
  have hs : Summable fun i => dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y] := by
    refine Summable.of_norm ?_
    simp only [Real.norm_eq_abs]
    exact summable_sbar F m hm W hW e e' X Y
  rw [Summable.tsum_sum (hs.comp_injective Sum.inl_injective) (hs.comp_injective Sum.inr_injective)]
  simp only [sbarTerm_inl F m hm W hW, dirDeriv_inr]
  rw [Lib.Taylor.tsum_wterm, tsum_mul_right]
  unfold sTot kEtot
  ring

theorem sbarKernel_eq (hN : 2 ≤ N) (F : Flow K) (m : ℕ) (hm : F.Def m) {Bj : ℕ → ℝ}
    (W : LocalTerms N K.c Bj) (hW : F.Wterm m hm = W.a) :
    _root_.YMFlow.M2.TorusMoment.sbarKernel F m hm = sTot F m hm W := by
  unfold _root_.YMFlow.M2.TorusMoment.sbarKernel
  have h : (fun (e e' : Link ℤ) (X Y : Lie N) =>
      ∑' i, dirDeriv (F.sbarTerm m hm 1 i) 0 ![e, e'] ![X, Y]) =
      fun e e' X Y => sTot F m hm W e e' * inner ℝ X Y := by
    funext e e' X Y
    exact tsum_sbar F m hm W hW e e' X Y
  rw [h]
  exact Lib.Resolvent.scalarPart_inner hN _

end YMFlow.M2.Proofs.TorusMoment
