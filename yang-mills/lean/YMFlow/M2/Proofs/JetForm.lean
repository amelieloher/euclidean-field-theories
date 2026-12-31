module

public import YMFlow.M2.Statements.Flow
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Ring.GeomSum
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.Paper.Defs.S9
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.CPolynomialDef
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor30

/-!
# x.jetform (08:307-320, Step 1 of the proof of p.perturbative; DES8A item 3)

* `PartCoup` (helper `Coup`): `a^{(h)}_0 = 1`, `a^{(0)}_i = a_i`, and `a^{(h)}_i` is the coefficient of order
  `i` of `Σ_m c_m u^m`, `u = Σ a_{i'} x^{i'}`, a polynomial in `a_1, …, a_i`.
* `PartValue` (helpers `Series`, `Eval`, `Value`): the Taylor coefficients of `s ↦ W'_h(exp(sB)) - W'_h(1)`
  are `(m!)⁻¹ D^mW'_h(1)(B, …, B)` (term-by-term differentiation of the cover sum), those of the factor
  `(1 + Σ a s^{2h'})^{1-h}` are the `a^{(h)}_i` in the even orders, and the product rule regroups the
  coefficient of `s^j` by the degree.
* `PartCoeff` (helper `Coeff`): differentiate the polynomial of `PartValue` along `B(t) = Σ t_i X_i δ_{e_i}`;
  the forms are symmetric.
-/

public section

namespace YMFlow.M2.Proofs.JetForm

theorem proof : ∀ (N : ℕ), _root_.YMFlow.M2.JetForm.Stmt N := fun _ =>
  ⟨Lib.Taylor.partCoeff, Lib.Taylor.partValue, Lib.Taylor.coupCoeff_zero, Lib.Taylor.coupCoeff_zero_left, Lib.Taylor.coupCoeff_poly⟩

end YMFlow.M2.Proofs.JetForm
