module

public import SigmaModel.Proofs.Step.LowExpansion.PolynomialGather
public import SigmaModel.Proofs.Step.WindowRetained.CommonMatrixGather

/-! Gathering polynomial terms at an arbitrary inner origin, LowWindowRetainedBound (L2057–L2060).
Adapts this repository's LowExpansion.PolynomialGather. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux

variable {n : ℕ} {X₀ : StepData} {Y o₀ : Lattice} {B : Finset Lattice} {V : Config Lattice n}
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
theorem poly_gather (j : ℕ)
    (hY : wide X₀.g Periods.plane X₀.M 20 {o₀} ⊆ Periods.plane.ball X₀.M' Y) :
    (∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide (X).g (X).T' (X).M 20 (insert o₀ P) ⊆ Periods.plane.ball X₀.M' Y),
      (X).polyExp st j o₀ P) =
      -∑ p ∈ polyOrders.filter (·.1 = j), X₀.b ^ ((p.2:ℤ)-p.1) *
        ∑ x ∈ (X).sites {o₀}, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
          if blocksOf (X).g (X).T (X).T' ((X).T.sites ((X).polyEdges r x)) ⊆ R then
            X₀.poly p.1 p.2 r * FormalInput.pathPoly I
              (readLegs X₀ Y V (B := B) Z) x r X₀.eps else 0 := by
  have hw : (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
      wide (X).g (X).T' (X).M 20 (insert o₀ P) ⊆ Periods.plane.ball X₀.M' Y) =
      (R).powerset := retained_filter_common X₀ Y o₀ hY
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

end SigmaModel.WindowRetained.CommonRead
