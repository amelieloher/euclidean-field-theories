module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# b.logdet-series and b.log-resolvent

p.obs.gaussian/bounds uses the real series for C E_N and weighted walks (L1129,
L1143–1150). l.obs.window/logdet uses the series for U₀ and the diagonal integrable
resolvent differences for A and its windows (L1165–1175, L1195–1202).
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Bg

/-- Real log determinant for a possibly nonsymmetric matrix perturbation.
The caller supplies the row bound q from L1149–1150 or L1166–1168.
Port the complex exponential version in balaban-lean (Apache-2.0, `LICENSE`),
`Balaban/LargeField/Base/BaseFRWhiteLogDetSeries.lean:det_one_add_eq_exp_tsum_trace`,
whose core is `Balaban/Green/FinalLogDetLocal.lean:det_one_sub_eq_exp_tsum_trace`. -/
def LogDetSeries.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) (q : ℝ),
    0 ≤ q → q < 1 → (∀ i, ∑ j, |X i j| ≤ q) →
    let a := fun k : ℕ => (-1 : ℝ) ^ k * (X ^ (k + 1)).trace / ((k : ℝ) + 1)
    0 < (1 + X).det ∧ Summable a ∧ Real.log (1 + X).det = ∑' k, a k

/-- Absolute closed-walk bounds per starting site, L1129 and L1150.
Use B i j = |X i j| exp(a dist(i,j)) or unweighted absolute entries. A power
of B sums products of these edge weights, with no cancellation. q is its row budget.
The geometric bounds include the case q = 0.
Port the row-power argument in balaban-lean (Apache-2.0, `LICENSE`),
`Balaban/Green/FinalLogDetLocal.lean:matrix_rowsum_pow_le`. -/
def LogDetWalkBudget.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (q : ℝ),
    0 ≤ q → q < 1 → (∀ i j, 0 ≤ B i j) → (∀ i, ∑ j, B i j ≤ q) →
    ∀ i, (∀ k : ℕ, (B ^ (k + 1)) i i ≤ q ^ (k + 1)) ∧
      Summable (fun k : ℕ => (B ^ (k + 1)) i i / ((k : ℝ) + 1)) ∧
      (∑' k : ℕ, (B ^ (k + 1)) i i / ((k : ℝ) + 1)) ≤ q / (1 - q)

/-- Integrate a diagonal resolvent difference as a whole on the positive half-line.
l.obs.window/logdet supplies positive definiteness by restricting the coercive
matrix at L1165, L1179. The individual diagonal integrals are the window logarithms. -/
def LogResolvent.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ), A.PosDef →
    let d := fun (i : ι) (v : ℝ) => (1 + v)⁻¹ - ((A + v • (1 : Matrix ι ι ℝ))⁻¹) i i
    (∀ i, IntegrableOn (d i) (Set.Ioi 0)) ∧
      Real.log A.det = ∑ i, ∫ v in Set.Ioi (0 : ℝ), d i v

end SigmaModel.Bg
