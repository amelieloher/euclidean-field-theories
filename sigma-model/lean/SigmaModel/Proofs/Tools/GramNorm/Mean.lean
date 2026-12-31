module

public import SigmaModel.Proofs.Tools.GramNorm.Gram
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Weighted absolute sums for Gaussian contraction (L1930–L1933, L1960–L1962). Use
monomial budgets to sum the Wick images of arbitrary absolutely bounded coefficient
families, and the polynomial estimates to obtain budgets at bounded degree.
-/

public section

namespace SigmaModel.Tools

open FormalBoundsEstimates

variable {X X' : Type} {ω η : Leg X X' → ℝ}

private abbrev Poly (X X' : Type) := MvPolynomial (Sym2 (Leg X X')) ℝ

-- Keep the product explicit: the library monomialWeight has a sealed definition.
private noncomputable abbrev wgt (ω : Leg X X' → ℝ) (m : Monomial X X') : ℝ :=
  m.prod (fun s k => letterWeight ω s ^ k)

private noncomputable abbrev mass (ω : Leg X X' → ℝ) (p : Poly X X') (m : Monomial X X') :
    ℝ := |p.coeff m| * wgt ω m

-- The degree estimates follow Step/Evaluation/WickDegree.lean.
end SigmaModel.Tools
