module

public import SigmaModel.Proofs.Exp.IntegralBase.ReadBuffers
public import SigmaModel.Proofs.Exp.IntegralBase.EnergyInput

/-! The fixed physical readout of SelectionIntegralBase, L1494–L1505. -/

public section

namespace SigmaModel.IntegralBase

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G')) (s : StepState n G G')
    (q' : Config G n)

open Classical in
@[expose] def AgreePhysical : Prop :=
  ∀ x ∈ physicalSites X s.B C ∪ X.fixed s.B s.m, q' x = s.q x

open Classical in
theorem agree_fixed (h : AgreePhysical X C s q') :
    ∀ x ∈ X.fixed s.B s.m, q' x = s.q x :=
  fun x hx => h x (Finset.mem_union_right _ hx)

open Classical in
theorem agree_attachment (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hm : s.m = StepOn.patternOf C)
    (hB : ∀ l ∈ C, X.supp l ⊆ s.B)
    (h : AgreePhysical X C s q') {l : StepLabel G G'} (hl : l ∈ C)
    (ha : hasAttachment l) (x : G)
    (hx : X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 (X.place l)) :
    q' x = s.q x := by
  have hn : ¬ l.IsMark := by cases l <;> simp_all [hasAttachment,StepLabel.IsMark]
  have hsub : wide X.g X.T' X.M 10 (X.place l) ⊆ X.supp l := by
    rw [StepOn.supp, ite_eq_right hn]
    exact wide_mono X.g X.T' X.M (by norm_num) (Finset.Subset.refl _)
  have hs : x ∈ X.sites s.B := (sites_iff_block X hg hc _ x).2 (hB l hl (hsub hx))
  rcases region_fixed_or_free X s.B s.m hs with hf | hf
  · exact agree_fixed X C s q' h x hf
  · apply h x
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨l,Finset.mem_filter.mpr ⟨hl,ha⟩, ?_⟩
    rw [← hm]
    exact Finset.mem_filter.mpr ⟨hf,hx⟩

open Classical in
theorem agree_mark (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : X.g.side ≤ X.M) (hm : s.m = StepOn.patternOf C)
    (hB : ∀ l ∈ C, X.supp l ⊆ s.B)
    (h : AgreePhysical X C s q') (x : G)
    (hx : X.Near s.m 20 (X.T.sitePlace x)) : q' x = s.q x := by
  obtain ⟨k,hk,hplace⟩ := near_mark_parent X hg hc hM s.m x hx
  rw [hm] at hk
  obtain ⟨l,hl,hkl⟩ := Finset.mem_biUnion.mp hk
  have he : X.place (StepOn.markLabel k) = X.place l ∧ l.IsMark := by
    cases l <;> simp_all [StepLabel.marks, StepOn.markLabel, StepOn.place, StepLabel.IsMark]
  have hsub : wide X.g X.T' X.M 30 (X.place (StepOn.markLabel k)) ⊆ X.supp l := by
    rw [he.1,StepOn.supp,ite_eq_left he.2]
    exact wide_mono X.g X.T' X.M (by norm_num) (Finset.Subset.refl _)
  have hs : x ∈ X.sites s.B := (sites_iff_block X hg hc _ x).2 (hB l hl (hsub hplace))
  rcases region_fixed_or_free X s.B s.m hs with hf | hf
  · exact agree_fixed X C s q' h x hf
  · apply h x
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    rw [← hm]
    exact Finset.mem_filter.mpr ⟨hf,hx⟩

open Classical in
theorem agree_near_origin (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 0 < X.M) (hm : s.m = StepOn.patternOf C)
    (hB : ∀ l ∈ C, X.supp l ⊆ s.B)
    (h : AgreePhysical X C s q') {l : StepLabel G G'} (hl : l ∈ C)
    (ha : hasAttachment l) (o : G') (ho : o ∈ X.place l) :
    AgreeNear X s q' (X.g.blockPlace (X.T'.lift o)) (3 * X.M) := by
  intro x hx
  apply agree_attachment X C s q' hg hc hm hB h hl ha x
  exact wide_mono X.g X.T' X.M (a := 3+1) (b := 10) (by norm_num)
    (Finset.singleton_subset_iff.mpr ho) (parent_wide_of_near_block X hg hc hM 3 x o hx)

open Classical in
theorem agree_place_sites (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hm : s.m = StepOn.patternOf C)
    (hB : ∀ l ∈ C, X.supp l ⊆ s.B)
    (h : AgreePhysical X C s q') {l : StepLabel G G'} (hl : l ∈ C)
    (ha : hasAttachment l) (P : Finset G') (hP : P ⊆ X.place l) :
    ∀ x ∈ X.sites P, q' x = s.q x := by
  intro x hx
  apply agree_attachment X C s q' hg hc hm hB h hl ha x
  exact wide_place_subset X.g X.T' X.M (a := 10) (by norm_num) (X.place l)
    (hP ((sites_iff_block X hg hc _ x).1 hx))

end SigmaModel.IntegralBase


