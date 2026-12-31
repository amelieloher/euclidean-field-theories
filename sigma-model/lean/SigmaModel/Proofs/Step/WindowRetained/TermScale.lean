module

public import SigmaModel.Proofs.Step.WindowRetained.FieldPower
public import SigmaModel.Proofs.Step.WindowRetained.TermCharge

/-! Regional size and entry bounds for ordinary retained terms, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open ExpPolynomialTerms

/-- The common scale includes all extra inputs needed by the local, matrix
and old-polynomial physical paths. -/
structure PhysicalTermScale {n : ℕ} (X : StepOn ℝ n Lattice Lattice)
    (B : Finset Lattice) (T : ℝ) : Prop extends FinitePathScale X B T where
  block_card : (B.card : ℝ) ≤ T
  site_card : ((X.sites B).card : ℝ) ≤ T
  plaquette_card : ((X.T'.plaquettesIn B).card : ℝ) ≤ T
  strength : 1 ≤ X.b
  strength_le : X.b ≤ T
  precision : ∀ x y, |X.prec x y| ≤ T
  covariance_all : ∀ x y, |X.covK B ∅ x y| ≤ T
  precision_range : ∀ x y, X.range < X.T.dist x y → X.prec x y = 0
  covariance_range : ∀ x y, X.range < X.T.dist x y → X.covK B ∅ x y = 0
  charge : ∀ p ∈ polyOrders, Summable (charge X.poly p) ∧
    ∑' r, charge X.poly p r ≤ T

/-- Both cutoff gaps dominate the common positive inverse-threshold budget. -/
structure CutoffPathScale {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (T t : ℝ) : Prop where
  pos : 0 < t
  one : t ≤ 1
  inv : t⁻¹ ≤ T
  graph : t ≤ X.u ^ 2 - (X.u/2) ^ 2
  attachment : t ≤ (3*X.Kc*X.u)^2 - (2*X.Kc*X.u)^2
  chart_pos : 0 < X.Kc*X.u
  chart_cap : 3*X.Kc*X.u ≤ 1/8

end SigmaModel.WindowRetained
