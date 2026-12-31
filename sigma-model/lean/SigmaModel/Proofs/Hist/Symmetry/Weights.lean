module

public import SigmaModel.Proofs.Hist.Symmetry.Collections
public import SigmaModel.Proofs.Hist.Symmetry.LocalWeight
public import SigmaModel.Proofs.Hist.InverseSupport.Main

/-! # HistorySymmetry: equivariance of the weighted inverse law (P2:L1857–1866). -/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySymmetry

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} (s : StepSymmetry d)

open HistoryInverseSupport (mem_memberList isHistory_of_mem pairwise_memberList foldl_undo_perm)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem mem_relabelCollection (γ : d.Collection) (h : d.Word) :
    h ∈ memberList (relabelCollection s γ) ↔ h ∈ (memberList γ).map (wordEquiv s) := by
  simp only [mem_memberList, List.mem_map]
  let e := addressPerm (addressPairs (anchor ∘ (slotEquiv s).symm) anchor
    (fun j => slotEquiv s (γ j)))
  change (∃ j, slotEquiv s (γ (e.symm j)) = Sum.inr h) ↔ _
  constructor
  · rintro ⟨j, hj⟩
    cases hslot : γ (e.symm j) with
    | inl u =>
      rw [hslot, slotEquiv_inl] at hj
      exact (Sum.inl_ne_inr hj).elim
    | inr g =>
      exact ⟨g, ⟨_, hslot⟩, by simpa only [hslot, slotEquiv_inr, Sum.inr.injEq] using hj⟩
  · rintro ⟨g, ⟨j, hj⟩, rfl⟩
    exact ⟨e j, by simp [hj]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem memberList_nodup {γ : d.Collection} (hγ : Collection.Valid d.cap γ) :
    (memberList γ).Nodup := by
  have h := pairwise_memberList γ hγ
  refine List.Pairwise.imp_of_mem (fun {g h'} hg _ hgh => ?_) h
  intro he
  subst h'
  obtain ⟨j, hj⟩ := (mem_memberList γ g).mp hg
  have hj' : j ∈ g.1.1 :=
    anchor_some_initial (hγ.1 j g hj).1 ((anchor_eq_some g j).mpr (hγ.1 j g hj).2)
  exact Finset.disjoint_left.mp hgh hj' hj'

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem memberList_relabel_perm {γ : d.Collection} (hγ : Collection.Valid d.cap γ)
    (hγ' : Collection.Valid d.cap (relabelCollection s γ)) :
    (memberList (relabelCollection s γ)).Perm ((memberList γ).map (wordEquiv s)) := by
  classical
  refine List.perm_of_nodup_nodup_toFinset_eq (memberList_nodup hγ')
    (List.Nodup.map (wordEquiv s).injective (memberList_nodup hγ)) ?_
  ext g
  simp only [List.mem_toFinset, mem_relabelCollection s]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem collectionUndo_relabel (hs : s.Valid d) (hl : ∀ j, (d.rules j).Local)
    {γ : d.Collection} (hγ : Collection.Valid d.cap γ)
    (hγ' : Collection.Valid d.cap (relabelCollection s γ)) (r : State X Y n) :
    Collection.undo (relabelCollection s γ) (s.act d r) = s.act d (Collection.undo γ r) := by
  unfold Collection.undo
  rw [foldl_undo_perm hl (memberList_relabel_perm s hγ hγ') (isHistory_of_mem _ hγ')
    (pairwise_memberList _ hγ')]
  generalize memberList γ = L
  induction L generalizing r with
  | nil => rfl
  | cons g L ih =>
    simp only [List.map_cons, List.foldl_cons, wordUndo_relabel s hs]
    exact ih _

theorem weight_relabel {C c₀ cPath : ℝ} {P : ℕ} (hn : 0 < n)
    (hp : RuleProperties d C P c₀ cPath) (hm : RuleSmooth d C P) (hs : s.Valid d)
    (hchart : ∀ r ∈ d.chart, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ d.chart)
    {γ : d.Collection} (hγ : Collection.Valid d.cap γ)
    (hγ' : Collection.Valid d.cap (relabelCollection s γ)) (r : State X Y n) :
    d.weight ∅ (s.act d r) (relabelCollection s γ) = d.weight ∅ r γ := by
  classical
  have ha : d.active ∅ (s.act d r) (relabelCollection s γ) ↔ d.active ∅ r γ := by
    simp only [StepData.active, hγ, hγ', true_and, Set.notMem_empty,
      mem_relabelCollection s, List.mem_map]
    refine and_congr (hs.2.2.2.1 r).symm ?_
    constructor
    · intro h g hg
      simpa only [localWeight_relabel s hn hp hm hs] using h (wordEquiv s g) ⟨g, hg, rfl⟩
    · rintro h g ⟨g', hg', rfl⟩
      simpa only [localWeight_relabel s hn hp hm hs] using h g' hg'
  by_cases h : d.active ∅ r γ
  · have hundo := hchart r h.1 γ hγ (fun g hg => subset_closure (h.2.2 g hg).2)
    unfold StepData.weight
    rw [ite_eq_left h, ite_eq_left (ha.mpr h), StepData.exponent, StepData.exponent,
      collectionUndo_relabel s hs hp.locality hγ hγ',
      hs.2.2.2.2.2.1 _ hundo, hs.2.2.2.2.2.1 _ h.1]
    congr 1
    rw [((memberList_relabel_perm s hγ hγ').map _).prod_eq, List.map_map]
    simp only [Function.comp_def, localWeight_relabel s hn hp hm hs]
  · simp only [StepData.weight, ite_eq_right h, ite_eq_right (ha.not.mpr h)]

end

end SigmaModel.HistorySymmetry

