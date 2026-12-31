module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings

/-! # Connectivity after replacing intrablock clusters by cliques

In GPPS §3.5, the pairing event uses the graph induced on the smaller
microscopic volume. When deleting unmarked interior points, connectivity
can be read from the same local clique edges as in the outer graph.
-/

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS
open Relation

private theorem local_path_site {X Y : Type} (site : X → Y) {inner : X → X → Prop}
    (hsite : ∀ a b, inner a b → site a = site b) {u v : X}
    (h : ReflTransGen inner u v) : site u = site v := by
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hsite _ _ hab)

private theorem local_path_in_sites {X Y : Type} (site : X → Y) {inner : X → X → Prop}
    (hsite : ∀ a b, inner a b → site a = site b) (D : Set Y) {u v : X}
    (hu : site u ∈ D) (h : ReflTransGen inner u v) :
    ReflTransGen (fun a b => site a ∈ D ∧ site b ∈ D ∧ inner a b) u v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h hab ih =>
    have ha := local_path_site site hsite h ▸ hu
    exact ih.tail ⟨ha, hsite _ _ hab ▸ ha, hab⟩

/-- Keeping every exterior endpoint and adding the clique on each local
component preserves connectivity between kept points, including after any
restriction by sites. -/
public theorem compressed_connected_iff {X Y : Type} (site : X → Y)
    (inner outer : X → X → Prop) (hsite : ∀ a b, inner a b → site a = site b)
    (P : Set X) (hP : ∀ a b, outer a b → a ∈ P ∧ b ∈ P) (D : Set Y)
    {u v : X} (hu : u ∈ P) (hv : v ∈ P) :
    ReflTransGen (fun a b => site a ∈ D ∧ site b ∈ D ∧ (inner a b ∨ outer a b)) u v ↔
      ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ site a ∈ D ∧ site b ∈ D ∧
        ((a ≠ b ∧ ReflTransGen inner a b) ∨ outer a b)) u v := by
  classical
  let full a b := site a ∈ D ∧ site b ∈ D ∧ (inner a b ∨ outer a b)
  let kept a b := a ∈ P ∧ b ∈ P ∧ site a ∈ D ∧ site b ∈ D ∧
      ((a ≠ b ∧ ReflTransGen inner a b) ∨ outer a b)
  change ReflTransGen full u v ↔ ReflTransGen kept u v
  constructor
  · intro h
    let finish (a b : X) (ha : a ∈ P) (hb : b ∈ P) (hD : site b ∈ D)
        (hab : ReflTransGen inner a b) : ReflTransGen kept a b := by
      by_cases he : a = b
      · subst b
        exact ReflTransGen.refl
      · have haD := (local_path_site site hsite hab).symm ▸ hD
        exact ReflTransGen.single ⟨ha, hb, haD, hD, Or.inl ⟨he, hab⟩⟩
    have split_path {w : X} (hw : ReflTransGen full u w) :
        ∃ a ∈ P, ReflTransGen kept u a ∧ ReflTransGen inner a w := by
      induction hw with
      | refl => exact ⟨u, hu, ReflTransGen.refl, ReflTransGen.refl⟩
      | @tail a b _ hab ih =>
        obtain ⟨w, hw, huw, hwa⟩ := ih
        obtain ⟨haD, hbD, hab | hab⟩ := hab
        · exact ⟨w, hw, huw, hwa.tail hab⟩
        · obtain ⟨ha, hb⟩ := hP a b hab
          exact ⟨b, hb, ((huw.trans (finish w a hw ha haD hwa)).tail
            ⟨ha, hb, haD, hbD, Or.inr hab⟩), ReflTransGen.refl⟩
    by_cases hD : site v ∈ D
    · obtain ⟨w, hw, huw, hwv⟩ := split_path h
      exact huw.trans (finish w v hw hv hD hwv)
    · have he : u = v := by
        cases h with
        | refl => rfl
        | tail _ hab => exact (hD hab.2.1).elim
      subst v
      exact ReflTransGen.refl
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | @tail a b _ hab ih =>
      obtain ⟨ha, _, haD, hbD, ⟨_, hab⟩ | hab⟩ := hab
      · exact (ih ha).trans (ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) a b
          (local_path_in_sites site hsite D haD hab))
      · exact (ih ha).tail ⟨haD, hbD, Or.inr hab⟩

end Phi44.Proofs.GPPS.Switch
