module

public import SigmaModel.Statements.Gap.LastParts
public import SigmaModel.Proofs.Gap.VertexGeometry.Incident
import SigmaModel.Proofs.Ends.Weights.Compare
import SigmaModel.Proofs.Gap.Annulus.Vertex
import SigmaModel.Proofs.Gap.GoodRing.Resample

/-!
# GapVertexGeometry: The four faces at a vertex, P2:L6187, L6227–6229
-/

public section

namespace SigmaModel

namespace GapVertexGeometry

open Cal Compact Gap

variable {K R : ℕ} [NeZero (R / K)]

private theorem spin_site_injective (hK : 0 < K) : Function.Injective (spinSite R K) := by
  have hl (c : ZMod (R / K)) : axisOwner K R (axisStart K R c) = c := by
    have := (axis_width (R := R) hK c.val).1
    simpa using (axis_owner_slot hK c (i := 0) (by omega)).1
  intro z z' he
  have h₁ : axisStart K R z.1 = axisStart K R z'.1 := congrArg Prod.fst he
  have h₂ : axisStart K R z.2 = axisStart K R z'.2 := congrArg Prod.snd he
  exact Prod.ext (by rw [← hl z.1, h₁, hl]) (by rw [← hl z.2, h₂, hl])

private theorem interior_near [NeZero R] (hK : 2 ≤ K) (hW : 3 ≤ R / K)
    (z : Site (R / K) (R / K)) :
    incidentInterior (K := K) (R := R) z ⊆ neighbourhood {spinSite R K z} (10 * K) := by
  intro x hx
  have hmem := (Finset.mem_sdiff.1 hx).1
  rw [incident_eq_rectangle (by omega : 2 ≤ R / K), Finset.mem_product] at hmem
  have h₁ := axis_dist_to_vertex (by omega : 0 < K) (by omega : 2 ≤ R / K) z.1 hmem.1
  have h₂ := axis_dist_to_vertex (by omega : 0 < K) (by omega : 2 ≤ R / K) z.2 hmem.2
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_univ _, spinSite R K z, by simp, ?_⟩
  change (x.1 - axisStart K R z.1).valMinAbs.natAbs +
    (x.2 - axisStart K R z.2).valMinAbs.natAbs ≤ 10 * K
  omega

private theorem card_incident_bonds [NeZero R] (hK : 2 ≤ K) (hW : 3 ≤ R / K)
    (z : Site (R / K) (R / K)) :
    (incidentBonds (K := K) (R := R) z).card ≤ 100 * K ^ 2 := by
  have bound (c : ZMod (R / K)) :
      (cyclicInterval (axisStart K R (c - 1)) (pairLength K R c)).card ≤ 5 * K := by
    have hl := (axis_width (R := R) (by omega : 0 < K) (c - 1).val).2
    have hr := (axis_width (R := R) (by omega : 0 < K) c.val).2
    apply (cyclicInterval_card_le _ _).trans
    unfold pairLength axisLength
    omega
  have hc : (incident (K := K) (R := R) z).card ≤ (5 * K) * (5 * K) := by
    rw [incident_eq_rectangle (by omega : 2 ≤ R / K), Finset.card_product]
    exact Nat.mul_le_mul (bound z.1) (bound z.2)
  calc
    (incidentBonds (K := K) (R := R) z).card ≤ 4 * (incidentInterior (R := R) z).card :=
      CompactReplacementWeights.card_touching_le _
    _ ≤ 4 * ((5 * K) * (5 * K)) :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card Finset.sdiff_subset).trans hc)
    _ = 100 * K ^ 2 := by ring

private theorem card_incident_interiors [NeZero R] (hK : 2 ≤ K) (hW : 3 ≤ R / K)
    (x : Site R R) :
    (Finset.univ.filter fun z => x ∈ incidentInterior (K := K) z).card ≤ 4 := by
  classical
  let a := axisOwner K R x.1
  let b := axisOwner K R x.2
  let P : Finset (ZMod (R / K)) := {a + 1, a}
  let Q : Finset (ZMod (R / K)) := {b + 1, b}
  have hsub : (Finset.univ.filter fun z => x ∈ incidentInterior (K := K) z) ⊆ P ×ˢ Q := by
    intro z hz
    have h := (mem_incident_interior hK hW).1 (Finset.mem_filter.1 hz).2
    have hor (c : ZMod (R / K)) (v : ZMod R)
        (hv : (v - axisStart K R (c - 1)).val < pairLength K R c) :
        c = axisOwner K R v + 1 ∨ c = axisOwner K R v := by
      rcases owner_of_axis_interior (by omega : 0 < K) (by omega : 2 ≤ R / K) c hv
        with he | he
      · exact Or.inl (eq_add_of_sub_eq he.symm)
      · exact Or.inr he.symm
    simpa [P, Q, a, b] using And.intro (hor z.1 x.1 h.1.2) (hor z.2 x.2 h.2.2)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (Finset.card_insert_le _ _) (Finset.card_insert_le _ _)

end GapVertexGeometry

open GapVertexGeometry in
theorem GapVertexGeometry.proof : GapVertexGeometry.Stmt := by
  intro K R hK hW _ _
  exact ⟨spin_site_injective (by omega), interior_near hK hW, card_incident_bonds hK hW,
    card_incident_interiors hK hW⟩

end SigmaModel
