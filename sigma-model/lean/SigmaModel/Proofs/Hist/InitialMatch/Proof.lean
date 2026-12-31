module

public import SigmaModel.Statements.Hist.Matches
import SigmaModel.Proofs.Hist.InitialMatch.Assemble
import SigmaModel.Proofs.Hist.InitialMatch.Transport
import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# HistoryInitialMatch: the matched rules of the first stage (P2:L1769, L2139–2150)

Target: `HistoryInitialMatch.Stmt`. The first stage has the labels of P2:L1493–1506: bonds and
sites. Labels whose test patch lies in the inner half of the match correspond
(`LabelRel`), their prescribed passes agree on matched states, so `EndpointMatches` gives the
agreement of the rules near each label. `matchedRules_of` extends it to the whole match. The
cutoffs of the first stage are one, with one-site stencils.

The threshold is `K = 4 (rcut + 1) + 20`.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

theorem HistoryInitialMatch.proof : HistoryInitialMatch.Stmt := by
  intro n _ t _
  refine ⟨4 * (t.rcut + 1) + 20, by omega, ?_⟩
  intro k D b B _ _ R R' _ _ hR hR' rules rules' hF hF' hp hp' same hM E E' budget cap
    budget' cap' A A' l _ hl m hm P
  have h20 : 4 * (t.rcut + 1) + 20 ≤ l := (Nat.le_mul_of_pos_right _ (by omega)).trans hl
  have hD : 20 * (D + 1) ≤ l := (Nat.mul_le_mul_right _ (by omega)).trans hl
  have hball : l / 2 + 2 * (t.rcut + 1) ≤ l := by omega
  refine HistoryInitialMatch.matchedRules_of (s := 10 * (D + 1))
    (initialData t b rules E budget cap) (initialData t b rules' E' budget' cap') P
    (initialPatch t) (initialPatch t) (B := B) (fun j => (hF.2.1 j).2.1)
    (fun j => (hF'.2.1 j).2.1) (fun _ => ⟨hp, hp'⟩)
    (fun j => (hF.2.1 j).2.2.2.2.2.2.2.2.2.2.1) (fun j => (hF'.2.1 j).2.2.2.2.2.2.2.2.2.2.1)
    (by omega) (HistoryInitialMatch.LabelRel t m) (fun _ _ h => h.1)
    (HistoryInitialMatch.labelRel_exists m t hball)
    (HistoryInitialMatch.labelRel_exists_symm m t (by omega) hball)
    (fun _ _ _ h h' =>
      HistoryInitialMatch.labelRel_right_unique m t (by omega) (by omega) h h')
    (fun _ _ _ h h' =>
      HistoryInitialMatch.labelRel_left_unique m t (by omega) (by omega) h h')
    ?_ ?_ (fun y => y.val.elim)
  · -- the rules near related labels
    intro j j' hj m₁ hg P₁ _ hf _
    have hne : (initialPatch t j).Nonempty := by
      rcases j with e | x
      · exact ⟨e.1, Finset.mem_insert_self _ _⟩
      · refine ⟨x, ?_⟩
        exact CompactPass.ball_of_dist (by simp [siteDist])
    refine hM j j' _ le_rfl hne m₁ (hg.trans hm) P₁ fun r r' hr => ?_
    refine HistoryInitialMatch.labelRel_pass m t r.1 r'.1 (by omega) (by omega) (by omega)
      hball b hj fun z hz => ?_
    have hz' : z.val ∈ neighbourhood (initialPatch t j) (10 * (D + 1)) :=
      mem_nbhd.mpr ⟨z.val, hz, by simp [siteDist]⟩
    exact (hr.1 ⟨z.val, hz'⟩).trans
      ((congrArg r'.1 (hf ⟨z.val, hz'⟩ z.property)).trans
        (congrArg r'.1 (P.fine_block ⟨z.val, z.property⟩)))
  · -- the cutoffs of the first stage
    intro x _
    have hx : x.val ∈ neighbourhood A l := x.property
    have he : (P.fine x).val = (m.equiv ⟨x.val, hx⟩).val := P.fine_block x
    refine ⟨Finset.singleton_subset_iff.mpr hx,
      Finset.singleton_subset_iff.mpr (P.fine x).property, fun y => ?_, fun _ _ _ => rfl⟩
    change y.val ∈ ({x.val} : Finset _) ↔ (m.equiv y).val ∈ ({(P.fine x).val} : Finset _)
    rw [Finset.mem_singleton, Finset.mem_singleton, he]
    exact ⟨fun h => by congr 2; exact Subtype.ext h,
      fun h => congrArg Subtype.val (m.equiv.injective (Subtype.ext h))⟩

end SigmaModel
