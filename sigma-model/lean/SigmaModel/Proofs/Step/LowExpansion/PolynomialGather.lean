module

public import SigmaModel.Proofs.Step.LowExpansion.PolynomialWindow

/-! Gathering the polynomial terms by their graph supports (L2057–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

/-- Collect a finite family of graphs by the unique support of each template. -/
theorem gather_graph_sum {A J : Type} [DecidableEq J]
    (R : Finset J) (G : A → Finset J) (f : A → ℝ)
    (hS : {a | G a ⊆ R}.Finite) :
    (∑ P ∈ (R).powerset, ∑' a, if G a = P then f a else 0) =
      ∑' a, if G a ⊆ R then f a else 0 := by
  let S := hS.toFinset
  have hzero (a : A) (ha : a ∉ S) : ¬ G a ⊆ R :=
    fun h => ha (Set.Finite.mem_toFinset hS |>.mpr h)
  have he (P : Finset J) (hp : P ∈ (R).powerset) :
      (∑' a, if G a = P then f a else 0) = ∑ a ∈ S, if G a = P then f a else 0 := by
    apply tsum_eq_sum
    intro a ha
    rw [ite_eq_right]
    intro h
    exact hzero a ha (h ▸ Finset.mem_powerset.mp hp)
  rw [Finset.sum_congr rfl he,Finset.sum_comm,tsum_eq_sum (s := S)]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_powerset]
  · intro a ha
    rw [ite_eq_right (hzero a ha)]

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "R" => matrixBlocks X₀ Y

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (hsym : (false,false,false) ∈ X₀.sym)
  (hu : 0 < X₀.u)
  (hshort : ∀ o ∈ matrixBlocks X₀ Y, ∀ e : EdgeOf Lattice,
    endWeight X₀.g Periods.plane Periods.plane e o ≠ 0 →
      ‖Periods.plane.diff
        ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calmState B V Z).q e‖ ≤ X₀.u/2)

include D h hsym hu hshort in
theorem poly_graph_read (p : ℕ × ℕ) (x : Lattice) :
    (∑ P ∈ (R).powerset, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      if blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) = P then
        (X).poly p.1 p.2 r * (X).graphMask st ((X).polyEdges r x) *
          polyTermOn X₀.sym r (toPlane x) (Periods.plane.extend (st).q)
      else 0) =
      ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        if blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R then
          X₀.poly p.1 p.2 r * FormalInput.pathPoly I
              (readLegs X₀ Y V (B := B) Z) x r X₀.eps else 0 := by
  rw [gather_graph_sum R _ _ (poly_retained_finite Z D p.2 x hsym)]
  apply tsum_congr
  intro r
  split_ifs with hr
  · rw [poly_retained_mask Z r x hr hu hshort, mul_one, poly_retained_read Z D h r x hr]
    rfl
  · rfl

include D h hsym hu hshort in
theorem poly_gather (j : ℕ)
    (hY : wide X₀.g Periods.plane X₀.M 20 {Y} ⊆ Periods.plane.ball X₀.M' Y) :
    (∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert Y P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).polyExp st j Y P) =
      -∑ p ∈ polyOrders.filter (·.1 = j), X₀.b ^ ((p.2:ℤ)-p.1) *
        ∑ x ∈ (X).sites {Y}, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
          if blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R then
            X₀.poly p.1 p.2 r * FormalInput.pathPoly I
              (readLegs X₀ Y V (B := B) Z) x r X₀.eps else 0 := by
  have hw : (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
      wide (X).g (X).T' (X).M 20 (insert Y P) ⊆ Periods.plane.ball X₀.M' Y) =
      (R).powerset := retained_filter_eq X₀ Y hY
  rw [hw]
  unfold StepOn.polyExp
  rw [Finset.sum_neg_distrib,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  refine Eq.trans ?_ (poly_graph_read Z D h hsym hu hshort p x)
  apply Finset.sum_congr rfl
  intro P _
  apply tsum_congr
  intro r
  by_cases he : blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) = P
  · simp only [he,ite_true]
    rfl
  · simp only [he,ite_false]

end SigmaModel.LowExpansionAux
