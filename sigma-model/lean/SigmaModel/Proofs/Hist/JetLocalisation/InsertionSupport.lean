module

public import SigmaModel.Proofs.Hist.JetLocalisation.Guard
public import SigmaModel.Proofs.Hist.Insertion.Collections

/-! Supported tuples in the short insertion comparison, P2:L2228–2231, P2:L2258–2268. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {c₀ M : ℝ} {s : ℕ}
  {r : State X Y n} {I : Fin m → X ⊕ Y} {γ : d.Collection}

/-- The inverse drop and chart conditions for one tuple of insertions. -/
structure Inserted (d : StepData X Y (Site R R) J n) (r : State X Y n)
    (ξ : d.Collection) : Prop where
  valid : Collection.Valid d.cap ξ
  support : ∀ g ∈ memberList ξ, r ∈ d.closedSupport g
  chart : Collection.undo ξ r ∈ d.chart

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insertMany_support (hdrop : Drop d c₀ r) {S : Finset (Finset (Fin m))}
    (g : S → d.Word) (hγ : Inserted d r γ) {E L : Set d.Word}
    (hg : insertionAllowed d g E L r I γ) :
    Inserted d r (insertMany d g γ) ∧
    c₀ * (∑ j : S, ((g j).1.count : ℝ)) ≤
      d.energy (Collection.undo (insertMany d g γ) r) - d.energy (Collection.undo γ r) := by
  let l : List d.Word := S.attach.toList.map g
  have hfold : l.foldl Collection.insert γ = insertMany d g γ := by rw [List.foldl_map]; rfl
  have hl : ∀ a ∈ l, a.IsHistory d.cap ∧ r ∈ d.closedSupport a := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨(hg.1 j).1, (hg.1 j).2.2.2.1⟩
  have hpair : l.Pairwise Word.compatible := by
    rw [List.pairwise_map]
    exact (Finset.nodup_toList _).pairwise_of_forall_ne fun j _ k _ hne => hg.2 j k hne
  have hc : ∀ a ∈ l, ∀ h ∈ memberList γ, a.compatible h := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact (hg.1 j).2.2.2.2.2
  obtain ⟨hv, hs, hd, _⟩ := insert_list hdrop l hl hpair γ hγ.valid hγ.support hc
  rw [hfold] at hv hs hd
  refine ⟨⟨hv, hs, (hdrop _ hv hs).1⟩, ?_⟩
  have hsum : (l.map fun a => a.1.count).sum = ∑ j : S, (g j).1.count := by
    rw [List.map_map, Finset.univ_eq_attach, ← Finset.sum_map_toList]
    rfl
  simpa only [hsum, Nat.cast_sum] using hd

omit [DecidableEq X] [DecidableEq Y] in
theorem short_support (hdrop : Drop d c₀ r) {E : Set d.Word} (hr : r ∈ d.chart)
    (hγ : Collection.Valid d.cap γ) : Inserted d r (shortCollection d E r M s I γ) := by
  have h := active_shortCollection E M s I hr hγ
  have hs : ∀ g ∈ memberList (shortCollection d E r M s I γ), r ∈ d.closedSupport g :=
    fun g hg => subset_closure (h.2.2 g hg).2
  exact ⟨h.2.1, hs, (hdrop _ h.2.1 hs).1⟩

end SigmaModel.HistoryJetLocalisation
