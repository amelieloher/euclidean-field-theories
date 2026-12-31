module

public import SigmaModel.Statements.Replace.Annular
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Compact.Margins.Distance

/-! Square and edge distances for CompactReplaceBoundary and
CompactReplaceQuadraticSaving (P2:L1406–1424). -/

public section

namespace SigmaModel.Replace
open Compact CompactPass Bg.PathGeometry

theorem mem_insideBonds {R : ℕ} (A : Finset (Site R R)) (e : Bond R) :
    e ∈ insideBonds A ↔ e.1 ∈ A ∧ e.tip ∈ A := by
  simp [insideBonds]

theorem insideBonds_mono {R : ℕ} {A B : Finset (Site R R)} (h : A ⊆ B) :
    insideBonds A ⊆ insideBonds B := by
  intro e he
  rw [mem_insideBonds] at he ⊢
  exact ⟨h he.1, h he.2⟩

theorem edgeBoxDistance_le {R : ℕ} (x : Site R R) (m : ℕ)
    (e : Bond R) {y : Site R R} (hy : y ∈ ball x m) :
    edgeBoxDistance x m e ≤ bondDistance y e := by
  unfold edgeBoxDistance
  exact ciInf_le (OrderBot.bddBelow _) (⟨y, hy⟩ : ball x m)

theorem edgeBoxDistance_lower {R : ℕ} [NeZero R] (x : Site R R) (m : ℕ)
    (e : Bond R) :
    max (siteMaxDist x e.1) (siteMaxDist x e.tip) ≤ m + edgeBoxDistance x m e + 1 := by
  have hx : x ∈ ball x m := ball_of_dist (by simp [siteDist])
  let : Nonempty (ball x m) := ⟨⟨x, hx⟩⟩
  have h : max (siteMaxDist x e.1) (siteMaxDist x e.tip) - (m + 1)
      ≤ edgeBoxDistance x m e := by
    apply le_ciInf
    intro y
    have hy := (mem_ball_iff x y.val m).mp y.property
    have ht := dist_to_bond_ends (Y := y.val) (e := e) le_rfl
    have h₁ := ScreenChains.maxDist_triangle x y.val e.1
    have h₂ := ScreenChains.maxDist_triangle x y.val e.tip
    have h₃ := (maxDist_le_dist y.val e.1).trans ht.1
    have h₄ := (maxDist_le_dist y.val e.tip).trans ht.2
    omega
  omega

end SigmaModel.Replace
