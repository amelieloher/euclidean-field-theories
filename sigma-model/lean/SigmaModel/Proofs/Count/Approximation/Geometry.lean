module

public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Exp.ResidualTerms.Geometry
public import SigmaModel.Proofs.Step.FormalContraction.Square

/-! # Finite support keys (L7062, L7073)
Connected supports of bounded cardinality at one anchor lie in a finite graph ball.
The distance argument adapts Loc/Difference/SparseFootprint.lean in this repository. -/

public section

namespace SigmaModel.CountApprox

/-- The distance within a connected finite support is strictly less than its size. -/
theorem connected_graphDist_lt_card {G : Type} [AddCommGroup G] (T : Periods G)
    {P : Finset G} (hP : T.Connected P) {x y : G} (hx : x ∈ P) (hy : y ∈ P) :
    T.graphDist x y < P.card := by
  classical
  have hit {z : G}
      (path : Relation.ReflTransGen (fun a b => b ∈ P ∧ T.Adj a b) x z) :
      ∀ j ≤ T.graphDist x z, ∃ v ∈ P, T.graphDist x v = j := by
    induction path with
    | refl =>
      intro j hj
      exact ⟨x, hx, by rw [ObsLoads.graphDist_self] at hj ⊢; omega⟩
    | @tail a z _ haz ih =>
      intro j hj
      by_cases h : j ≤ T.graphDist x a
      · exact ih j h
      · have hd := Tools.graphDist_triangle T x a z
        have ha := Tools.graphDist_adj_le T haz.2
        exact ⟨z, haz.1, by omega⟩
  have hsub : Finset.range (T.graphDist x y + 1) ⊆ P.image (T.graphDist x) := by
    intro j hj
    obtain ⟨v, hv, he⟩ := hit (hP x hx y hy) j (by simpa using hj)
    exact Finset.mem_image.mpr ⟨v, hv, he⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using hcard

/-- Only finitely many bounded connected supports containing a fixed site,
together with an edge subset inside each support, are possible. -/
theorem finite_anchored_keys {G : Type} [AddCommGroup G] (T : Periods G) (x : G) (k : ℕ) :
    {p : Finset G × Finset (EdgeOf G) |
      x ∈ p.1 ∧ T.Connected p.1 ∧ p.1.card ≤ k ∧ T.sites p.2 ⊆ p.1}.Finite := by
  classical
  let B := ResidualWalks.graphBall T k x
  let E : Finset (EdgeOf G) := B ×ˢ (Finset.univ : Finset (Fin 2))
  refine ((B.powerset ×ˢ E.powerset).finite_toSet).subset ?_
  intro p hp
  rcases hp with ⟨hx, hc, hk, he⟩
  have hP : p.1 ⊆ B := fun y hy =>
    (ResidualWalks.graphBall_mem T).mpr ((connected_graphDist_lt_card T hc hx hy).le.trans hk)
  have hE : p.2 ⊆ E := by
    intro e he'
    apply Finset.mem_product.mpr
    refine ⟨hP (he ?_), Finset.mem_univ _⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he')
  exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hP, Finset.mem_powerset.mpr hE⟩

/-- Square symmetries act injectively on lattice sites. -/
theorem symMap_injective (g : Bool × Bool × Bool) : Function.Injective (symMap g) := by
  intro x y h
  rw [FormalContraction.symMap_apply, FormalContraction.symMap_apply] at h
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  obtain ⟨a, b, c⟩ := g
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> simp_all

end SigmaModel.CountApprox
