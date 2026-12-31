module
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
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Paper.Defs.Formal
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Torus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Paper.Defs.S8
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Resolvent.Resolvent01
import YMFlow.Lib.Series.Series06

/-!
# The Laplace integral of the block average is `I_ε` (gauge fixing)

`laplaceInt K W L_c c' β B` (03:58-65, the fields one on the tree) equals `I_{c'}(exp(β^{-1/2}B))` (08:115,
the region `𝒱_{c'}`): both are `∫ 1[|x_f| ≤ c'] f(ext x) Π_{f ∉ 𝒯} dx_f` (`integral_regionV_fix`, copied; the
integrand of `laplaceInt` depends only on the free links, and the tree links integrate to one).
`continuousOn_logT` is copied from the M2 proof of x.laplaceasymp (`LaplaceAsymp/CV/Region.lean`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open MeasureTheory Set Metric
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The integrand of `laplaceInt` at the field `treeOne U` is the integrand of `I_ε`. -/
theorem laplace_integrand_eq (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    {Lc : ℕ+} (β : ℝ) (V : Field (Torus Lc) (SU N)) (X : Field (Torus (K.fineSide Lc)) (SU N)) :
    Real.exp (-(∑ h : Fin (q + 1), β ^ ((1 : ℝ) - h) * (W h).onTorus X) -
        β * ∑ e, rho (V e * (K.qLocal X e)⁻¹)) = Lib.Critical.integrandI K W β V X := by
  rw [Lib.Critical.integrandI, Lib.Series.sum_fin_succ_rpow, torusPhi]
  congr 1
  ring

/-- **`laplaceInt` is `I_{c'}`.** -/
theorem laplaceInt_eq_Ieps (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) {c' : ℝ} (hc' : 0 ≤ c') (hδ : 4 * c' ≤ K.δ₀) (β : ℝ) (B : Field (Torus Lc) (Lie N))
    (hm : AEStronglyMeasurable ({x : FreeT K.b (K.fineSide Lc) → SU N | ∀ f, absSU (x f) ≤ c'}.indicator
      fun x => Lib.Critical.integrandI K W β (expField (β ^ (-(1 : ℝ) / 2) • B)) (Lib.Resolvent.treeExt K.b (K.fineSide Lc) x))
      (Measure.pi fun _ => haarSU N)) :
    laplaceInt K W Lc c' β B = Ieps K W β c' (expField (β ^ (-(1 : ℝ) / 2) • B)) := by
  rw [Lib.Critical.Ieps_eq_integrandI, Lib.Critical.integral_regionV_fix K Lc hc' _
    (fun U hU => Lib.Critical.integrandI_treeFix K W β Lc hδ _ U hU) hm, laplaceInt]
  rw [← Lib.Haar.integral_free K.b (K.fineSide Lc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hiff : (∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c') ↔
      (fun f : FreeT K.b (K.fineSide Lc) => U f.1) ∈
        {x : FreeT K.b (K.fineSide Lc) → SU N | ∀ f, absSU (x f) ≤ c'} :=
    ⟨fun h f => h f.1 f.2, fun h e he => h ⟨e, he⟩⟩
  simp only
  rw [Lib.Graphs.treeOne_eq_extT, laplace_integrand_eq]
  by_cases hU : ∀ e, ¬ inTreeT K.b e → absSU (U e) ≤ c'
  · rw [if_pos hU, indicator_of_mem (hiff.1 hU)]
  · rw [if_neg hU, indicator_of_notMem (fun h => hU (hiff.2 h))]

end YMFlow.M2.Proofs.Output
