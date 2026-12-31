module

public import SigmaModel.Proofs.Hist.ObservationMatch.StencilGeometry
public import SigmaModel.Proofs.Hist.ObservationMatch.SignedSites
public import SigmaModel.Proofs.Hist.ObservationMatch.Bonds

/-!
# Observation patch correspondences on fine and coarse sites

P2:L1769 and P2:L2176.
-/

public section

open SigmaModel.Compact SigmaModel.FineMatch SigmaModel.CompactPenaltyRegularity

namespace SigmaModel.HistoryObservationMatch

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {l : ℕ} {m : Match A A' l}

@[expose] def coarseSites (m : Match A A' l) :
    SignedSites (· ∈ neighbourhood A l) (· ∈ neighbourhood A' l) where
  equiv := m.equiv
  sign := m.sign
  sign_ok := m.sign_ok
  unit_iff x y i := by simpa using match_unit_iff m x y i 1 (Or.inr rfl)

@[expose] def fineSites (P : RulePatchMap g.index id g'.index id m) (hg : g.Legal) (hg' : g'.Legal)
    (hP : P.GridOffsets) :
    SignedSites (fun x => g.index x ∈ neighbourhood A l)
      (fun x => g'.index x ∈ neighbourhood A' l) where
  equiv := P.fine
  sign := m.sign
  sign_ok := m.sign_ok
  unit_iff := fine_unit_iff hg hg' hP

/-- The matched sites preserve adjacency in both directions. -/
theorem SignedSites.adjacency {R R' : ℕ} [NeZero R] [NeZero R']
    {D : Site R R → Prop} {D' : Site R' R' → Prop}
    (E : SignedSites D D') (hR : 3 ≤ R) (hR' : 3 ≤ R') (x y : Subtype D) :
    siteDist (E.equiv x).val (E.equiv y).val = 1 ↔ siteDist x.val y.val = 1 := by
  have forward {Q T : ℕ} [NeZero Q] [NeZero T] {U : Site Q Q → Prop}
      {V : Site T T → Prop} (F : SignedSites U V) (hT : 3 ≤ T)
      (a b : Subtype U) (h : siteDist a.val b.val = 1) :
      siteDist (F.equiv a).val (F.equiv b).val = 1 := by
    have step_case (a b : Subtype U) (i : Fin 2) (h : b.val = a.val + offs Q (unit i)) :
        siteDist (F.equiv a).val (F.equiv b).val = 1 := by
      obtain ⟨e, hh⟩ := bond_of_turn F.sign_ok _ _ i ((F.unit_iff a b i).mp h)
      have he := siteDist_tip hT e
      obtain ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩ := hh
      · rwa [he₁, he₂] at he
      · rwa [he₁, he₂, Bg.PathGeometry.dist_comm] at he
    obtain ⟨e, he⟩ := exists_joins h
    have ht : e.tip = e.1 + offs Q (unit e.2) := by rw [offs_unit]; rfl
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact step_case a b e.2 (by rwa [h₁, h₂] at ht)
    · rw [Bg.PathGeometry.dist_comm]
      exact step_case b a e.2 (by rwa [h₁, h₂] at ht)
  refine ⟨fun h => ?_, forward E hR' x y⟩
  simpa only [SignedSites.symm, Equiv.symm_apply_apply] using
    forward E.symm hR (E.equiv x) (E.equiv y) h

end SigmaModel.HistoryObservationMatch
