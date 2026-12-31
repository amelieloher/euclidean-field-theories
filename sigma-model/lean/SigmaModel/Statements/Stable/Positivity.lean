module

public import SigmaModel.Defs.Stable.Law
public import SigmaModel.Statements.Bg.Sphere.Moments

/-!
# Graph correlation signs and torus specialization

Node u.s1415.positivity, L6190 and L6512. The graph-to-torus identity uses
the nearest-neighbour convention in L200–L209.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel

/-- u.s1415.positivity, L6190 and L6512. Absolute expansion of the bonds and
`Bg.SphereMonomialSigns.Stmt` give a nonnegative mean for every coordinate monomial,
also allowing repeated factors (L5527). Each finite coordinate product is continuous
on the compact configuration space and the graph law is finite. -/
def RotorMonomialNonnegative.Stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (V : Type) [Fintype V] (g : SpinGraph V), g.Ferromagnetic →
    ∀ (m : ℕ) (a : Fin m → V × Fin n),
    Integrable (fun q => ∏ j, (q (a j).1 : Amb n) (a j).2) (g.law n) ∧
    0 ≤ ∫ q, (∏ j, (q (a j).1 : Amb n) (a j).2) ∂g.law n

/-- u.s1415.positivity, L6190 and L6512. Sum the two-coordinate cases of
`RotorMonomialNonnegative.Stmt`. The spin dot product is continuous and bounded.
This is the finite-volume input to the positivity part of the corrected statement. -/
def RotorCorrelationNonnegative.Stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (V : Type) [Fintype V] (g : SpinGraph V), g.Ferromagnetic →
    ∀ x y, 0 ≤ g.correlation n x y

/-- u.s1415.positivity and p.mass.comparison, instances at L6190, L6572 and L6612.
On legal sides the oriented nearest-neighbour bonds occur once, and the two
density exponents differ by a constant since each spin has norm one.
The Gibbs laws in this equality use continuous densities against the same product law. -/
def RotorTorusLaw.Stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w →
    ∀ β : ℝ, 0 ≤ β →
    (torusSpinGraph β t w).Ferromagnetic ∧ (torusSpinGraph β t w).law n = torusLaw β t w n

end SigmaModel
