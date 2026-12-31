module

public import SigmaModel.Proofs.Step.WindowRetained.PolyPhysicalPath

/-! One grouped polynomial order on the active chart, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset LiftFlatScore ExpPolynomialTerms

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn ℝ n Lattice Lattice) (B : Finset Lattice)
  (V q : D → Config Lattice n) (a : D)

local notation "st" => (fun t => StepState.mk B ∅ (V t) (q t))

/-- The grouped old term as a function of the physical parameter. -/
@[expose] noncomputable def polyOrderField (P : Finset Lattice) (o : Lattice)
    (p : ℕ × ℕ) (t : D) : ℝ :=
  ∑ x ∈ X.sites {o}, ∑' (r : Fin p.2 → Site 0 0 × Site 0 0),
    if blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P then
      X.poly p.1 p.2 r * X.graphMask (st t) (X.polyEdges r x) *
        polyTermOn X.sym r (toPlane (X.T.lift x)) (X.T.extend (q t)) else 0

/-- The individual grouped polynomial order has the common absolute jet budget. -/
theorem poly_order_budget (hT : X.T = Periods.plane) (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hsym : (false,false,false) ∈ X.sym)
    (P : Finset Lattice) (hP : P ⊆ B) (o : Lattice) (p : ℕ × ℕ)
    (hp : p ∈ polyOrders) (R M : ℝ) (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hcharge : Summable (charge X.poly p))
    (hq : ∀ x ∈ X.sites B, LiftFlatScore.JetAt 8 (fun t => (q t x : Amb n)) a R)
    (hmask : ∀ (x : Lattice) (r : Fin p.2 → Site 0 0 × Site 0 0),
      blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P →
      LiftFlatScore.JetAt 8 (fun t => X.graphMask (st t) (X.polyEdges r x)) a M) :
    let A := 2 ^ 8 * M * (7 * 3 ^ 8 * (2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2) ^ 3);
    LiftFlatScore.JetAt 8 (polyOrderField X B V q P o p)
      a (A * grouped X p (o,P)) := by
  intro A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp' : p.2 ≤ 3 := by
    simp only [polyOrders,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  exact grouped_poly_path_jet X B V q a hT hg hc hsym P hP o p hp' A hA hcharge
    (fun x hx r hr => poly_graph_charge_jet X B V q a hT hg hc P hP x p hp'
      r hr R M hR hM hq (hmask x r hr))

end SigmaModel.WindowRetained

