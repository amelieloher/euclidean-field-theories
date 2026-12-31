module

public import SigmaModel.Proofs.Hist.ObservationMatch.PatchSites
public import SigmaModel.Proofs.Hist.ObservationMatch.FiniteSupport
public import SigmaModel.Proofs.Moves.FineMatch.Means
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Statements.Hist.Matches

/-!
# Transport of the observation cutoffs

P2:L1095–1103, P2:L1769 and P2:L2176.
-/

public section

open SigmaModel.Compact SigmaModel.FineMatch SigmaModel.Hist
open SigmaModel.CompactPenaltyRegularity SigmaModel.Bg.PathGeometry

namespace SigmaModel.HistoryObservationMatch

/-- The cutoff at a site reads only the bonds in the matched square around it. -/
theorem cutoff_eq {R R' n : ℕ} [NeZero R] [NeZero R']
    {D : Site R R → Prop} {D' : Site R' R' → Prop}
    (E : SignedSites D D') (hR : 3 ≤ R) (hR' : 3 ≤ R') (t : Tests)
    (ht : 2 * (t.rcut + 1) ≤ R) (ht' : 2 * (t.rcut + 1) ≤ R')
    (x : Subtype D) (hD : ∀ z ∈ ball x.val (t.rcut + 1), D z)
    (q : Config (Site R R) n) (q' : Config (Site R' R') n)
    (hq : ∀ y : Subtype D, y.val ∈ ball x.val (t.rcut + 1) →
      q y.val = q' (E.equiv y).val) :
    t.χ q x.val = t.χ q' (E.equiv x).val := by
  classical
  obtain ⟨-, hD', hm⟩ := E.square_match x (Or.inl hD)
  let e : ball x.val (t.rcut + 1) ≃ ball (E.equiv x).val (t.rcut + 1) :=
    { toFun := fun y => ⟨(E.equiv ⟨y.val, hD _ y.property⟩).val, (hm _).mp y.property⟩
      invFun := fun y => ⟨(E.equiv.symm ⟨y.val, hD' _ y.property⟩).val, (hm _).mpr (by
        rw [Equiv.apply_symm_apply]
        exact y.property)⟩
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  obtain ⟨β, hβ⟩ := exists_bond_equiv e hR hR' fun a b =>
    E.adjacency hR hR' ⟨a.val, hD _ a.property⟩ ⟨b.val, hD _ b.property⟩
  have hdist (y : ball x.val (t.rcut + 1)) :
      siteDist (E.equiv x).val (e y).val = siteDist x.val y.val := by
    rw [dist_comm (E.equiv x).val, dist_comm x.val]
    exact E.square_dist x ⟨y.val, hD _ y.property⟩ hD y.property ht ht'
  have he : t.Ezero q x.val = t.Ezero q' (E.equiv x).val := by
    unfold Tests.Ezero
    rw [sum_supported (fun f : Bond R =>
          f.1 ∈ ball x.val (t.rcut + 1) ∧ f.tip ∈ ball x.val (t.rcut + 1)),
        sum_supported (fun f : Bond R' =>
          f.1 ∈ ball (E.equiv x).val (t.rcut + 1) ∧ f.tip ∈ ball (E.equiv x).val (t.rcut + 1)),
        ← Equiv.sum_comp β]
    · refine Finset.sum_congr rfl fun f _ => ?_
      have hc := chord_of_joins (hβ f) (hq ⟨f.val.1, hD _ f.property.1⟩ f.property.1)
        (hq ⟨f.val.tip, hD _ f.property.2⟩ f.property.2)
      have hd : bondDistance (E.equiv x).val (β f).val = bondDistance x.val f.val := by
        unfold bondDistance
        obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hβ f
        · rw [h₁, h₂, hdist, hdist]
        · rw [h₁, h₂, hdist, hdist, min_comm]
      simp only [hc, hd]
    all_goals
      intro f hf
      rw [ite_eq_right]
      intro h
      obtain ⟨h₁, h₂⟩ := CompactPass.dist_to_bond_ends h
      exact hf ⟨CompactPass.ball_of_dist h₁, CompactPass.ball_of_dist h₂⟩
  unfold Tests.χ
  rw [he]

variable {n : ℕ} {a a' : ObservationMoveInput n} {φ : ℝ → ℝ} {t : Tests}
  {cm : PassProfile (1 / 4) (1 / 2)} {b : ℝ}
  {rules : a.Rules} {rules' : a'.Rules} {E : PathEquivs rules} {E' : PathEquivs rules'}
  {budget cap budget' cap' : ℕ}
  {A : Finset a.g.Y} {A' : Finset a'.g.Y} {l : ℕ} {m : Match A A' l}
  (P : RulePatchMap a.g.index id a'.g.index id m)

theorem fine_cutoffs (hg : a.g.Legal) (hg' : a'.g.Legal) (hP : P.GridOffsets)
    (hR : 3 ≤ a.g.fine) (hR' : 3 ≤ a'.g.fine)
    (ht : 2 * (t.rcut + 1) ≤ a.g.fine) (ht' : 2 * (t.rcut + 1) ≤ a'.g.fine)
    (x : {x : a.g.X // a.g.index x ∈ neighbourhood A l}) :
    patchCutoffs (observationData a φ t cm b rules E budget cap)
      (observationData a' φ t cm b rules' E' budget' cap') P
      (Sum.inl x.val) (Sum.inl (P.fine x).val) := by
  classical
  let F := fineSites P hg hg' hP
  change ((ball x.val (t.rcut + 1)).image a.g.index ⊆ neighbourhood A l ∨
      (ball (P.fine x).val (t.rcut + 1)).image a'.g.index ⊆ neighbourhood A' l) → _
  intro h
  obtain ⟨hD, hD', hm⟩ := F.square_match x (h.imp
    (fun h z hz => h (Finset.mem_image_of_mem _ hz))
    (fun h z hz => h (Finset.mem_image_of_mem _ hz)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact hD w hw
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact hD' w hw
  · intro Y
    change Y.val ∈ (ball x.val (t.rcut + 1)).image a.g.index ↔
      (m.equiv Y).val ∈ (ball (P.fine x).val (t.rcut + 1)).image a'.g.index
    constructor
    · intro hY
      obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hY
      let w₀ : {w : a.g.X // a.g.index w ∈ neighbourhood A l} := ⟨w, hD w hw⟩
      refine Finset.mem_image.mpr ⟨(P.fine w₀).val, (hm w₀).mp hw, ?_⟩
      rw [P.fine_block, show (⟨a.g.index w, hD w hw⟩ : neighbourhood A l) = Y from
        Subtype.ext he]
    · intro hY
      obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hY
      let w₀ := P.fine.symm ⟨w, hD' w hw⟩
      have h₁ := P.fine_block w₀
      dsimp only [w₀] at h₁
      rw [Equiv.apply_symm_apply, he] at h₁
      refine Finset.mem_image.mpr ⟨w₀.val, (hm w₀).mpr ?_, ?_⟩
      · simpa only [w₀, F, fineSites, Equiv.apply_symm_apply] using hw
      · exact congrArg Subtype.val (m.equiv.injective (Subtype.ext h₁.symm))
  · intro r r' hr
    exact cutoff_eq F hR hR' t ht ht' x hD r.1 r'.1 (fun y _ => hr.1 y)

theorem noise_cutoffs (hg : a.g.Legal) (hg' : a'.g.Legal) (hP : P.GridOffsets)
    (hφ : IsBump φ) (y : neighbourhood A l) :
    patchCutoffs (observationData a φ t cm b rules E budget cap)
      (observationData a' φ t cm b rules' E' budget' cap') P
      (Sum.inr y.val) (Sum.inr (P.observation y).val) := by
  intro _
  refine ⟨Finset.singleton_subset_iff.mpr y.property,
    Finset.singleton_subset_iff.mpr (P.observation y).property, fun z => ?_, fun r r' hr => ?_⟩
  · change z.val ∈ ({y.val} : Finset _) ↔
      (m.equiv z).val ∈ ({(P.observation y).val} : Finset _)
    rw [observation_val, Finset.mem_singleton, Finset.mem_singleton]
    exact ⟨fun h => congrArg (fun w => (m.equiv w).val) (Subtype.ext h),
      fun h => congrArg Subtype.val (m.equiv.injective (Subtype.ext h))⟩
  · have hV : r.2 y.val = r'.2 (m.equiv y).val := by
      rw [← observation_val P y]
      exact hr.2 y
    have hm := match_mean hg hg' hP hφ y r.1 r'.1 (fun x _ => hr.1 x)
    have hn := match_noiseChord hg hg' hP hφ y r.1 r'.1 r.2 r'.2 (fun x _ => hr.1 x) hV
    change extendPass (cm.f (1 - ‖a.g.mean φ r.1 y.val‖))
        (t.noiseCut.f (a.g.noiseChord φ r.1 r.2 y.val)) =
      extendPass (cm.f (1 - ‖a'.g.mean φ r'.1 (P.observation y).val‖))
        (t.noiseCut.f (a'.g.noiseChord φ r'.1 r'.2 (P.observation y).val))
    rw [observation_val P, hm, hn]

end SigmaModel.HistoryObservationMatch
