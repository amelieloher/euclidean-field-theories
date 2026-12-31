module

public import SigmaModel.Proofs.Step.WindowRetained.PolyOrdersBudget

/-! The ordinary old polynomial exponent admits a grouped absolute derivative
majorant on the active chart, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset LiftFlatScore ExpPolynomialTerms

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn ℝ n Lattice Lattice) (B : Finset Lattice)
  (V q : D → Config Lattice n) (a : D)

local notation "st" => (fun t => StepState.mk B ∅ (V t) (q t))

/-- A graph mask bound uniform on the admitted graph keys follows from the
finite regional fine-bond count. -/
theorem regional_graph_mask (C : ℝ)
    (hC : ∀ E : Finset (EdgeOf Lattice), ∀ R t : ℝ,
      1 ≤ R → 0 < t → t ≤ 1 → t ≤ X.u ^ 2 - (X.u / 2) ^ 2 →
      (∀ x ∈ X.T.sites E, LiftFlatScore.JetAt 8 (fun z => (q z x : Amb n)) a R) →
      LiftFlatScore.JetAt 8 (fun z => X.graphMask (st z) E) a
        (((1 + (E.card : ℝ)) * (C * t⁻¹ ^ 8 * R ^ 16)) ^ 8))
    (hC₀ : 1 ≤ C) (R t : ℝ) (hR : 1 ≤ R) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hgap : t ≤ X.u ^ 2 - (X.u / 2) ^ 2)
    (hq : ∀ x ∈ X.sites B, LiftFlatScore.JetAt 8 (fun z => (q z x : Amb n)) a R)
    (E : Finset (EdgeOf Lattice)) (hE : X.T.sites E ⊆ X.sites B) :
    LiftFlatScore.JetAt 8 (fun z => X.graphMask (st z) E) a
      (((1 + ((X.edges B).card : ℝ)) * (C * t⁻¹ ^ 8 * R ^ 16)) ^ 8) := by
  classical
  have hsub : E ⊆ X.edges B := by
    intro e he
    simp only [StepOn.edges,Periods.bondsIn,mem_filter,mem_product,mem_univ,and_true]
    constructor
    · apply hE
      unfold Periods.sites
      simp only [mem_union,mem_image]
      exact Or.inl ⟨e,he,rfl⟩
    · apply hE
      unfold Periods.sites
      simp only [mem_union,mem_image]
      exact Or.inr ⟨e,he,rfl⟩
  apply (hC E R t hR ht ht₁ hgap (fun x hx => hq x (hE hx))).mono
  gcongr

/-- Sum the absolute graph derivative bounds over the retained polynomial orders,
with no dependence on the cardinality of the support-label set. -/
theorem poly_exp_budget (hT : X.T = Periods.plane) (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hsym : (false,false,false) ∈ X.sym)
    (P : Finset Lattice) (hP : P ⊆ B) (o : Lattice) (j : ℕ)
    (R M : ℝ) (hR : 1 ≤ R) (hM : 0 ≤ M) (hb : 1 ≤ X.b)
    (hcharge : ∀ p ∈ polyOrders, Summable (charge X.poly p))
    (hq : ∀ x ∈ X.sites B, LiftFlatScore.JetAt 8 (fun t => (q t x : Amb n)) a R)
    (hmask : ∀ (p : ℕ × ℕ) (x : Lattice) (r : Fin p.2 → Site 0 0 × Site 0 0),
      blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P →
      LiftFlatScore.JetAt 8 (fun t => X.graphMask (st t) (X.polyEdges r x)) a M) :
    let A := 2 ^ 8 * M * (7 * 3 ^ 8 * (2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2) ^ 3);
    LiftFlatScore.JetAt 8 (fun t => X.polyExp (st t) j o P) a
      (X.b ^ 2 * A * ∑ p ∈ polyOrders.filter (·.1 = j), grouped X p (o,P)) := by
  intro A
  apply poly_orders_budget X B V q a P o j A (by dsimp [A]; positivity) hb
  intro p hp
  exact poly_order_budget X B V q a hT hg hc hsym P hP o p (mem_filter.mp hp).1 R M hR hM
    (hcharge p (mem_filter.mp hp).1) hq (hmask p)

end SigmaModel.WindowRetained
