module

public import YMFlow.M2.Proofs.TorusMoment.Moment
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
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
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import YMFlow.Paper.Defs.HS
public import YMFlow.Defs.Admissible
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Resolvent.Resolvent09
import YMFlow.Lib.Taylor.Taylor27

/-!
# Weighted rows of the kernel of local terms

For local terms `W` with rate `c`, `Σ_z exp((c/2)|z_1|) |K((0,2),(z,2))| ≤ C(c) C_2` (M1 DerivNorm,
part 1, copied, and `|K(e,e')| ≤ ‖D²W(1)(e,e')‖`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem kernel_le_norm (hN : 2 ≤ N) (W : LocalTerms N c Cj) (e e' : Link ℤ) :
    |W.kernel e e'| ≤ ‖coverForm W.a 2 one_le_two ![e, e']‖ := by
  obtain ⟨a⟩ := Lib.Misc.exists_idx hN
  set u := lieBasis N a
  have h1 := Lib.Resolvent.coverForm_scalar W (Lib.OneStep.coverForm_eq_hessian' W) (Lib.OneStep.coverForm_summable W) e e' u u
  have hu : ‖u‖ = 1 := (lieBasis N).orthonormal.1 a
  have hin : inner ℝ u u = (1 : ℝ) := Lib.Taylor.inner_basis_self a
  rw [hin, mul_one] at h1
  rw [← h1, ← Real.norm_eq_abs]
  refine ((coverForm W.a 2 one_le_two ![e, e']).le_opNorm ![u, u]).trans ?_
  simp [Fin.prod_univ_two, hu]

theorem natAbs_le_tupleDiam (z : Pt ℤ) :
    (z 0).natAbs ≤ tupleDiam (![((0 : Pt ℤ), (1 : Dir)), (z, 1)] : Fin 2 → Link ℤ) := by
  unfold tupleDiam
  refine le_trans ?_ (Finset.le_sup (f := fun st : Fin 2 × Fin 2 =>
    ldist ((![((0 : Pt ℤ), (1 : Dir)), (z, 1)] : Fin 2 → Link ℤ) st.1)
      ((![((0 : Pt ℤ), (1 : Dir)), (z, 1)] : Fin 2 → Link ℤ) st.2)) (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
  show (z 0).natAbs ≤ pdist (0 : Pt ℤ) z
  unfold pdist
  refine le_trans ?_ (Finset.le_sup (f := fun i => CoordAbs.cabs ((0 : Pt ℤ) i - z i)) (Finset.mem_univ 0))
  show (z 0).natAbs ≤ ((0 : Pt ℤ) 0 - z 0).natAbs
  simp

theorem row_le_wnorm (F : Form N 2) (ν : ℝ) (hν : 0 ≤ ν) :
    ∑' z : Pt ℤ, ENNReal.ofReal (Real.exp (ν * ((z 0).natAbs : ℝ))) *
        (‖F ![((0 : Pt ℤ), (1 : Dir)), (z, 1)]‖₊ : ℝ≥0∞) ≤ F.wnorm ν := by
  let g : Pt ℤ → {es : Fin 2 → Link ℤ // es 0 = ((0 : Pt ℤ), (1 : Dir))} :=
    fun z => ⟨![((0 : Pt ℤ), (1 : Dir)), (z, 1)], rfl⟩
  have hg : Function.Injective g := by
    intro z z' h
    have := congrArg (fun es : {es : Fin 2 → Link ℤ // es 0 = ((0 : Pt ℤ), (1 : Dir))} => (es.1 1).1) h
    simpa [g] using this
  let G : {es : Fin 2 → Link ℤ // es 0 = ((0 : Pt ℤ), (1 : Dir))} → ℝ≥0∞ := fun es =>
    ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)
  have h1 : ∀ z, ENNReal.ofReal (Real.exp (ν * ((z 0).natAbs : ℝ))) *
      (‖F ![((0 : Pt ℤ), (1 : Dir)), (z, 1)]‖₊ : ℝ≥0∞) ≤ G (g z) := fun z => by
    refine mul_le_mul_left ?_ _
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hν))
    exact_mod_cast natAbs_le_tupleDiam z
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  refine (ENNReal.tsum_comp_le_tsum_of_injective hg G).trans ?_
  unfold Form.wnorm
  exact le_iSup₂_of_le ((0 : Pt ℤ), (1 : Dir)) (0 : Fin 2) le_rfl

theorem real_of_ennreal {ι : Type*} (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (B : ℝ) (hB : 0 ≤ B)
    (h : ∑' i, ENNReal.ofReal (g i) ≤ ENNReal.ofReal B) :
    Summable g ∧ ∑' i, g i ≤ B := by
  have hne : ∑' i, ENNReal.ofReal (g i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable g := by
    have := ENNReal.summable_toReal hne
    refine this.congr fun i => ?_
    exact ENNReal.toReal_ofReal (hg i)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hg hs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h

/-- **Weighted rows**: `Σ_z exp((c/2)|z_1|) |K((0,2),(z,2))| ≤ C(c) C_2`. -/
theorem wrow (hN : 2 ≤ N) (W : LocalTerms N c Cj) (hCj : 0 ≤ Cj 2) :
    Summable (fun z : Pt ℤ => Real.exp (c / 2 * ((z 0).natAbs : ℝ)) * |row W.kernel z|) ∧
      ∑' z : Pt ℤ, Real.exp (c / 2 * ((z 0).natAbs : ℝ)) * |row W.kernel z| ≤
        Lib.Resolvent.const c 2 * Cj 2 := by
  have hc := W.c_pos
  have hwt : _root_.YMFlow.DerivNorm.weight W.a c 2 ≤ ENNReal.ofReal (Cj 2) := W.summable 2
  have hw : _root_.YMFlow.DerivNorm.weight W.a c 2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwt
  have hp := (Lib.Resolvent.part1 one_le_two hc W.a hw).2
  have hK := Lib.Resolvent.const_pos hc 2
  refine real_of_ennreal _ (fun z => by positivity) _ (by positivity) ?_
  refine le_trans ?_ ((row_le_wnorm _ (c / 2) (by positivity)).trans (hp.trans ?_))
  · refine ENNReal.tsum_le_tsum fun z => ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    calc ENNReal.ofReal |row W.kernel z|
        ≤ ENNReal.ofReal ‖coverForm W.a 2 one_le_two ![((0 : Pt ℤ), (1 : Dir)), (z, 1)]‖ :=
          ENNReal.ofReal_le_ofReal (kernel_le_norm hN W _ _)
      _ = _ := by rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  · rw [ENNReal.ofReal_mul hK.le]
    exact mul_le_mul_right hwt _

end YMFlow.M2.Proofs.TorusMoment
