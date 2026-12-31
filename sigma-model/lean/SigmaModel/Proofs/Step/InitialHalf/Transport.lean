module

public import SigmaModel.Proofs.Step.InitialHalf.Weight

/-!
# InitialDensityHalf: transport of component weights

Weights are functions of their keys, bond chords and witness relations.
This transport lemma handles the covariance and small-support agreement
requirements of L1048–L1055 and L1093.
-/

@[expose] public section

namespace SigmaModel.InitialHalf

open Bg.Polymer
open scoped Classical

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (T : Periods G) (T' : Periods G') {n : ℕ}

theorem transport_weight (S : StepGeometry) (M : ℕ) (u β : ℝ)
    (v : G → G') (E : EdgeOf G → EdgeOf G')
    (P : Finset G) (J : Finset (EdgeOf G)) (q : Config G n) (q' : Config G' n)
    (hl : label T M P J ↔ label T' M (P.image v) (J.image E))
    (hi : Set.InjOn E (insideEdges T P : Set (EdgeOf G)))
    (hinside : insideEdges T' (P.image v) = (insideEdges T P).image E)
    (hdiff : ∀ e ∈ insideEdges T P, ‖T.diff q e‖ = ‖T'.diff q' (E e)‖)
    (hhit : ∀ e ∈ insideEdges T P, ∀ f ∈ J,
      hit T S.rStar u q e f ↔ hit T' S.rStar u q' (E e) (E f)) :
    weight T' S M u β (P.image v) (J.image E) q' = weight T S M u β P J q := by
  by_cases h : label T M P J
  · have h' := hl.mp h
    have hJ : J ⊆ insideEdges T P := by
      rw [h.1]
      exact support_inside T M J
    have hlong : (∀ e ∈ J.image E, u < ‖T'.diff q' e‖) ↔ (∀ e ∈ J, u < ‖T.diff q e‖) := by
      constructor
      · intro hh e he
        rw [hdiff e (hJ he)]
        exact hh _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      · intro hh e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        rw [← hdiff e' (hJ he')]
        exact hh _ he'
    have hsecond (e : EdgeOf G) (he : e ∈ insideEdges T P) :
        secondLoss T' S u (J.image E) (E e) q' = secondLoss T S u J e q := by
      unfold secondLoss
      rw [hdiff e he]
      have hh : (∃ f ∈ J.image E, hit T' S.rStar u q' (E e) f) ↔
          (∃ f ∈ J, hit T S.rStar u q e f) := by
        constructor
        · rintro ⟨f, hf, hfhit⟩
          obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
          exact ⟨f', hf', (hhit e he f' hf').mpr hfhit⟩
        · rintro ⟨f, hf, hfhit⟩
          exact ⟨E f, Finset.mem_image.mpr ⟨f, hf, rfl⟩, (hhit e he f hf).mp hfhit⟩
      by_cases ht : ∃ f ∈ J, hit T S.rStar u q e f
      · rw [ite_eq_left (hh.mpr ht), ite_eq_left ht]
      · rw [ite_eq_right (fun h => ht (hh.mp h)), ite_eq_right ht]
    have hr : removed T' S M u (J.image E) q' = removed T S M u J q := by
      unfold removed
      rw [← h.1, ← h'.1, hinside, Finset.sum_image hi]
      rw [Finset.sum_image (hi.mono hJ)]
      congr 1
      · exact Finset.sum_congr rfl fun e he => by rw [hdiff e (hJ he)]
      · exact Finset.sum_congr rfl hsecond
    unfold weight
    by_cases ht : ∀ e ∈ J, u < ‖T.diff q e‖
    · rw [ite_eq_left ⟨h', hlong.mpr ht⟩, ite_eq_left ⟨h, ht⟩, hr]
    · rw [ite_eq_right (fun hh => ht (hlong.mp hh.2)), ite_eq_right (fun hh => ht hh.2)]
  · unfold weight
    rw [ite_eq_right (fun hh => h (hl.mpr hh.1)), ite_eq_right (fun hh => h hh.1)]

/-- An isomorphism on a finite label set preserves overlap connectedness. -/
theorem connected_transport {A A' B B' : Type} [DecidableEq A']
    (e : A → A') (J : Finset A) (s : A → Finset B) (s' : A' → Finset B')
    (hi : Set.InjOn e (J : Set A))
    (hd : ∀ a ∈ J, ∀ b ∈ J, Disjoint (s a) (s b) ↔ Disjoint (s' (e a)) (s' (e b))) :
    connected s J ↔ connected s' (J.image e) := by
  let f : ↥(J : Set A) → ↥(J.image e : Set A') :=
    fun a => ⟨e a, Finset.mem_image.mpr ⟨a, a.property, rfl⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (hi a.property b.property (congrArg Subtype.val h))
    · intro b
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp b.property
      exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  let iso : (overlapGraph s).induce (J : Set A) ≃g
      (overlapGraph s').induce (J.image e : Set A') :=
    ⟨Equiv.ofBijective f hb, by
      intro a b
      change (overlapGraph s').Adj (e a) (e b) ↔ (overlapGraph s).Adj a b
      rw [overlapGraph, overlapGraph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
      have he : e a ≠ e b ↔ a.val ≠ b.val := by
        exact not_congr ⟨fun h => hi a.property b.property h, congrArg e⟩
      rw [he, ← hd a a.property b b.property, ← hd b b.property a a.property]⟩
  exact iso.connected_iff

theorem disjoint_image_iff {A B : Type} [DecidableEq B] (v : A → B) {P U V : Finset A}
    (hi : Set.InjOn v (P : Set A)) (hU : U ⊆ P) (hV : V ⊆ P) :
    Disjoint U V ↔ Disjoint (U.image v) (V.image v) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hb
    obtain ⟨a', ha', he'⟩ := Finset.mem_image.mp hb'
    have hsame := hi (hU ha) (hV ha') (he.trans he'.symm)
    exact Finset.disjoint_left.mp h ha (hsame.symm ▸ ha')
  · intro h
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    exact Finset.disjoint_left.mp h (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      (Finset.mem_image.mpr ⟨a, ha', rfl⟩)

end SigmaModel.InitialHalf
