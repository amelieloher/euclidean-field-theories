module

public import SigmaModel.Defs.Stable.Law
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Two source fields and coefficient comparison

Nodes u.s1415.typreal and p.mass.comparison, L6514–L6547.
-/

@[expose] public section

open Filter MeasureTheory MvPolynomial

namespace SigmaModel

noncomputable section

/-- The open truncated cone at the selected sites. Unused coordinates are unrestricted. -/
def RotorDirections {V : Type*} {d : ℕ} (A : Finset V) (v : V × Fin (d + 1) → ℝ) : Prop :=
  ∀ i ∈ A, 0 < v (i, 0) ∧ (∑ j : Fin d, v (i, j.succ) ^ 2) < v (i, 0) ^ 2 ∧
    (∑ j : Fin (d + 1), v (i, j) ^ 2) < 1

/-- The random variable X_D at L6516. -/
def rotorDirectionalSource {V : Type*} {d : ℕ} (A : Finset V)
    (v : V × Fin (d + 1) → ℝ) (q : Config V (d + 1)) : ℂ :=
  ∑ i ∈ A, (Complex.I * (v (i, 0) : ℂ) * ((q i : Amb (d + 1)) 0 : ℂ) +
    ∑ j : Fin d, (v (i, j.succ) : ℂ) * ((q i : Amb (d + 1)) j.succ : ℂ))

/-- The normalized two-field moment generating function at L6517. -/
def SpinGraph.twoField {V : Type*} [Fintype V] (g : SpinGraph V) {d : ℕ}
    (A B : Finset V) (v : V × Fin (d + 1) → ℝ) (z w : ℂ) : ℂ :=
  ∫ q, Complex.exp (z * rotorDirectionalSource A v q + w * rotorDirectionalSource B v q)
    ∂g.law (d + 1)

/-- Complex evaluation in two variables of a real polynomial. -/
def rotorBiEval (p : MvPolynomial (Fin 2) ℝ) (z w : ℂ) : ℂ :=
  aeval ![z, w] p

/-- The limit in L6519, after specializing the unused coordinates at zero. -/
def RotorBiApprox (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ p : ℕ → MvPolynomial (Fin 2) ℝ,
    (∀ j (z w : ℂ), 0 < z.im → 0 < w.im → rotorBiEval (p j) z w ≠ 0) ∧
    TendstoLocallyUniformly
      (fun j (zw : ℂ × ℂ) => rotorBiEval (p j) zw.1 zw.2) (fun zw => f zw.1 zw.2) atTop

/-- The branch-independent negative mixed logarithmic derivative used in L6521.
The estimates evaluate it only where the polynomial has no zeros. -/
def rotorLogResponse (f : ℂ → ℂ → ℂ) (z w : ℂ) : ℂ :=
  -deriv (fun v => deriv (fun u => f u v) z / f z v) w

/-- The mixed derivative at (0,0), first in w and then in z. -/
def rotorMixedAtZero (f : ℂ → ℂ → ℂ) (a b : ℕ) : ℂ :=
  iteratedDeriv a (fun z => iteratedDeriv b (f z) 0) 0

/-- The comparison radius at L6519, used with positive m. -/
def rotorComparisonRadius (m : ℕ) : ℝ := 1 / (8 * (m : ℝ))

end

end SigmaModel
