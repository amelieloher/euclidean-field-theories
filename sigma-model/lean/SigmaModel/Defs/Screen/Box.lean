module

public import SigmaModel.Defs.Screen.Analytic
public import SigmaModel.Defs.Cluster.Screening

/-!
# Box laws and trace moments for screening
e.scr.fix and e.scr.exterior, L5729–L5735, L5810–L5825 and L5850–L5854.
The interior spin law is the fixed conditional law on a finite set of sites.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc Bg

noncomputable section

variable {n t w : ℕ}

/-- A square and its nearest-neighbour collar embed in the ambient lattice.
A zero period denotes a planar direction. -/
def IsScreenBox (t w side : ℕ) : Prop :=
  0 < side ∧ (t = 0 ∨ max 3 (side + 2) ≤ t) ∧ (w = 0 ∨ max 3 (side + 2) ≤ w)

/-- Unnormalised weighting of the original conditional probability law, L5729. -/
def screenWeightedLaw (β : ℝ) (X : Finset (Site t w)) (η : Config (Site t w) n)
    (J : Config (Site t w) n → ℝ) : Measure (Config X n) :=
  (condLaw β X η).withDensity fun q => ENNReal.ofReal (J (glue X q η))

/-- The right-hand scalar inverse norm in the fixing inequality at a given speed. -/
def screenScalarInverse (β : ℝ) (X : Finset (Site t w)) (η : Config (Site t w) n)
    (J G : Config (Site t w) n → ℝ) (s : Site t w → ℝ) : ℝ :=
  let ν := screenWeightedLaw β X η J
  minCost (fun x : X => s x / √β) (funCls ν fun q => G (glue X q η))

/-- a_Q = β Z_j(Q) / b(ℓ_j), with h_j = ℓ_j/B_j. -/
def screenTraceTest (L r₀ j : ℕ) (β B : ℝ) (a : Site t w) (η : Config (Site t w) n) : ℝ :=
  β * traceRatio β ((L : ℝ) ^ j / B) a (L ^ j) η / screenLog r₀ ((L : ℝ) ^ j)

/-- The trace bound over all small squares contained in X. The law is the extension of
the exterior law, so the averaging includes the spins of X outside each test square.
The corrected statement allows every side of X. The supremum includes 1, even when there are no tests. -/
def screenTraceBound (L r₀ J : ℕ) (β : ℝ) (B : ℕ → ℝ) (X : Finset (Site t w))
    (μ : Measure (Config (Site t w) n)) : ℝ≥0∞ :=
  1 ⊔ ⨆ (j : {j : ℕ // j ≤ J}) (a : {a : X // square (a : Site t w) (L ^ (j : ℕ)) ⊆ X}),
    eLpNorm (screenTraceTest L r₀ j β (B j) (a : Site t w)) 2 μ ^ 2

end

end SigmaModel
