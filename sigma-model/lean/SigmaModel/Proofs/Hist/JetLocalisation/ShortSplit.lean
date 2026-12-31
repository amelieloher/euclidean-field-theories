module

public import SigmaModel.Proofs.Hist.JetLocalisation.Separation

/-! The occupied slots split across far label sets in `HistoryJetLocalisation`, P2:L2278. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {I : Fin m → X ⊕ Y} {s : ℕ} {M : ℝ}
  {γ : d.Collection} {r : State X Y n} {E : Set d.Word} {A D : Finset (Fin m)}

/-- Combine two collections occupying disjoint sets of slots. -/
@[expose] def mergeCollections (η ξ : d.Collection) : d.Collection :=
  fun j => Sum.elim (fun _ => ξ j) Sum.inr (η j)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
private theorem labelled_neighbourhood_union (h : A ∪ D = Finset.univ) :
    Compact.neighbourhood (jetSites d I Finset.univ) s =
      Compact.neighbourhood (jetSites d I A) s ∪ Compact.neighbourhood (jetSites d I D) s := by
  classical
  rw [← h, jetSites, Finset.image_union]
  ext x
  simp [Compact.neighbourhood, jetSites, or_and_right, exists_or]

omit [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem shortCollection_split (h : A ∪ D = Finset.univ) :
    shortCollection d E r M s I γ =
      mergeCollections (shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ)
        (shortCollection d E r M s (I ∘ D.orderEmbOfFin rfl) γ) := by
  classical
  have hA := HistLog.jetSites_sub (d := d) I A Finset.univ
  have hD := HistLog.jetSites_sub (d := d) I D Finset.univ
  rw [HistLog.map_univ_orderEmb] at hA hD
  funext j
  unfold shortCollection mergeCollections
  cases hj : γ j
  · simp [hj]
  · simp only [hj, hA, hD, labelled_neighbourhood_union h, Finset.inter_union_distrib_left,
      Finset.union_nonempty]
    split_ifs <;> simp_all

omit [DecidableEq X] [DecidableEq Y] in
theorem shortSides_compatible {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (hM : SizeBound d M) (hs : 1 ≤ s)
    (hsep : 10 * s ≤ setDistance (jetSites d I A) (jetSites d I D))
    (hγ : Collection.Valid d.cap γ)
    {g h : d.Word}
    (hg : g ∈ memberList (shortCollection d E r M s (I ∘ A.orderEmbOfFin rfl) γ))
    (hh : h ∈ memberList (shortCollection d E r M s (I ∘ D.orderEmbOfFin rfl) γ)) :
    g.compatible h := by
  obtain ⟨j, hj⟩ := HistoryInverseSupport.mem_memberList _ _ |>.mp hg
  obtain ⟨k, hk⟩ := HistoryInverseSupport.mem_memberList _ _ |>.mp hh
  have hg := shortCollection_eq_inr hj
  have hh := shortCollection_eq_inr hk
  refine compatible_of_sites_disjoint hp (shortSites_disjoint hs hsep hM
    (hγ.1 j g hg.1).1 (hγ.1 k h hh.1).1 hg.2.2.1 hh.2.2.1 ?_ ?_)
  · simpa only [HistLog.jetSites_sub, HistLog.map_univ_orderEmb] using hg.2.2.2.2
  · simpa only [HistLog.jetSites_sub, HistLog.map_univ_orderEmb] using hh.2.2.2.2

end SigmaModel.HistoryJetLocalisation

