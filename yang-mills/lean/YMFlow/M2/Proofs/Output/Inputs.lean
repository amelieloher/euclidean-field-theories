module

public import YMFlow.Paper.Defs.S8
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import YMFlow.M2.Statements.Flow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import YMFlow.Lib.Torus.Torus06
public import YMFlow.M2.Statements.Heat
public import YMFlow.Paper.Defs.S9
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
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Defs.Admissible
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.Defs.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep09
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent08

/-!
# The inputs of l.graphs for local actions

For local actions `W_0, …, W_q` whose kernel `K = D²W_0(1)` satisfies part (ii) of d.admissible: `K` is in a
class `InClass η (c/2)` (`exists_class`, copied), and for every `n` the forms `D^lW_h(1)` (`actionForms`) are
symmetric, translation invariant and of norm at most `η⁻¹` at the rate `c/2` (DerivNorm (1)), for `η` small.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open scoped ENNReal

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem inClass_mono {η η' ν : ℝ} {Kq : Kern} (h : InClass η ν Kq) (hη' : 0 < η') (hle : η' ≤ η) :
    InClass η' ν Kq := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hη : 0 < η := hη'.trans_le hle
  have hinv : η⁻¹ ≤ η'⁻¹ := inv_anti₀ hη' hle
  refine ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal hinv), fun A => ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hle (Lib.Resolvent.curlSq_nonneg A)).trans (h4 A).1
  · exact (h4 A).2.trans (mul_le_mul_of_nonneg_right hinv (Lib.Resolvent.curlSq_nonneg A))

/-- DerivNorm (1) for the functions of local terms at the rate `c`. -/
theorem wnorm_coverForm_le (hDN : DerivNorm.Stmt N) (l : ℕ) (hl : 1 ≤ l) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Cj : ℕ → ℝ) (W : LocalTerms N c Cj),
      (coverForm W.a l hl).wnorm (c / 2) ≤ ENNReal.ofReal (C * max (Cj l) 0) := by
  obtain ⟨C, hC, h⟩ := hDN.1 l hl c hc
  refine ⟨C, hC, fun Cj W => ?_⟩
  have hw := Lib.OneStep.weight_le_Output W l
  have hne : DerivNorm.weight W.a c l ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw
  have hck : ∀ X, IsCk (l : WithTop ℕ∞) (W.a X) X := fun X U =>
    (W.smooth X U).of_le (by exact_mod_cast le_top)
  refine ((h W.a W.dep hck hne).2).trans ?_
  rw [ENNReal.ofReal_mul hC.le]
  gcongr
  exact hw.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

theorem actionForms_of_le {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {h l : ℕ} (hh : h ≤ q)
    (hl : 1 ≤ l) : actionForms W h l = coverForm (W ⟨h, by omega⟩).a l hl := by
  simp [actionForms, hl, show h < q + 1 by omega]

/-- The inputs of l.graphs up to the weight `n`. -/
theorem exists_inputs (hDN : DerivNorm.Stmt N) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C) (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ InClass η (c / 2) (W 0).kernel ∧
      GraphsInput q n η (c / 2) (actionForms W) := by
  have hc : 0 < c := (W 0).c_pos
  obtain ⟨C₂, hC₂⟩ := hW
  obtain ⟨η₀, hη₀, hη₀1, hcl⟩ := Lib.Resolvent.exists_class (N := N) hc Cj C₂
  have hD : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (hl : 1 ≤ l) (W' : LocalTerms N c Cj),
      (coverForm W'.a l hl).wnorm (c / 2) ≤ ENNReal.ofReal C := by
    intro l
    by_cases hl : 1 ≤ l
    · obtain ⟨C, hC, h⟩ := wnorm_coverForm_le hDN l hl hc
      exact ⟨C * max (Cj l) 0, by positivity, fun hl' W' => h Cj W'⟩
    · exact ⟨0, le_rfl, fun hl' => absurd hl' hl⟩
  choose Cl hCl0 hCl using hD
  set M : ℝ := ∑ l ∈ Finset.range (n + 3), Cl l with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun l _ => hCl0 l
  set η := min η₀ (M + 1)⁻¹ with hη
  have hηpos : 0 < η := lt_min hη₀ (inv_pos.2 (by linarith))
  refine ⟨η, hηpos, (min_le_left _ _).trans hη₀1, inClass_mono (hcl _ hC₂) hηpos (min_le_left _ _),
    fun h hh l hl2 _ hj => ?_⟩
  have hl : 1 ≤ l := by omega
  rw [actionForms_of_le W hh hl]
  refine ⟨Lib.Gaussian.coverForm_symm _ l hl, Lib.OneStep.coverForm_transInv _ (W _).dep l hl, (hCl l hl _).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Cl l ≤ M := Finset.single_le_sum (f := Cl) (fun l _ => hCl0 l)
    (Finset.mem_range.2 (by omega))
  have h2 : M + 1 ≤ η⁻¹ := by
    have := inv_anti₀ hηpos (min_le_right η₀ (M + 1)⁻¹)
    rwa [inv_inv] at this
  linarith

end YMFlow.M2.Proofs.Output
