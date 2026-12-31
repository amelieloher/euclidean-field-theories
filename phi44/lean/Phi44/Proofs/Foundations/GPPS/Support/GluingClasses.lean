module

public import Phi44.Proofs.Foundations.GPPS.Support.GluePaths
import Phi44.Proofs.Foundations.GPPS.Support.Connection

/-! # The classes of marked vertices under a vertex identification -/

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def markedVertices {α V : Type} [Fintype α] (e : α ↪ V) : Finset V :=
  Finset.univ.map e

noncomputable def markedClass {α V : Type} [Fintype α] (e : α ↪ V)
    (r : α → α → Prop) (i : α) : Finset V := by
  classical
  exact (Finset.univ.filter (r i)).map e

def realizesClasses {α V : Type} [Fintype V] (e : α ↪ V) (r : α → α → Prop)
    (q : CurrentPair V) : Prop :=
  ∀ a b, IsingConnected Finset.univ (q.1 + q.2) (e a) (e b) ↔ r a b

def mergedClasses {α : Type} (r : α → α → Prop) (i j : α) (a b : α) : Prop :=
  r a b ∨ (r i a ∧ r j b) ∨ (r i b ∧ r j a)

theorem mem_markedVertices {α V : Type} [Fintype α] (e : α ↪ V) {z : V} :
    z ∈ markedVertices e ↔ z ∈ Set.range e := by
  simp [markedVertices, Set.mem_range]

theorem mem_markedClass {α V : Type} [Fintype α] (e : α ↪ V)
    (r : α → α → Prop) (i : α) {z : V} :
    z ∈ markedClass e r i ↔ ∃ a, r i a ∧ e a = z := by
  simp [markedClass]

theorem markedClass_subset {α V : Type} [Fintype α] (e : α ↪ V)
    (r : α → α → Prop) (i : α) : markedClass e r i ⊆ markedVertices e := by
  intro z hz
  obtain ⟨a, _, rfl⟩ := (mem_markedClass e r i).mp hz
  exact (mem_markedVertices e).mpr ⟨a, rfl⟩

theorem onMarkedPath_connected {α V : Type} [Fintype α] [Fintype V]
    {e : α ↪ V} {r : α → α → Prop} {q : CurrentPair V} (hr : realizesClasses e r q)
    {i : α} {x : V} (hx : onMarkedPath (currentGraph (q.1 + q.2)) (markedClass e r i) x) :
    IsingConnected Finset.univ (q.1 + q.2) (e i) x := by
  obtain ⟨u, hu, v, _, _, p, _, hp⟩ := hx
  obtain ⟨a, ha, rfl⟩ := (mem_markedClass e r i).mp hu
  exact ((hr i a).mpr ha).trans (mem_component.mp (walk_mem_component p hp))

private theorem component_marked_iff {α V : Type} [Fintype V] {e : α ↪ V}
    {r : α → α → Prop} {q : CurrentPair V} (hr : realizesClasses e r q)
    {x : V} {i : α} (hx : IsingConnected Finset.univ (q.1 + q.2) (e i) x) (a : α) :
    e a ∈ component (q.1 + q.2) x ↔ r i a :=
  ⟨fun h => (hr i a).mp (hx.trans (mem_component.mp h)),
    fun h => mem_component.mpr ((isingConnected_symm hx).trans ((hr i a).mpr h))⟩

private theorem mergedClasses_iff {α : Type} {r : α → α → Prop}
    (he : Equivalence r) {i j : α} (hij : ¬ r i j) (a b : α) :
    (((r i a ↔ r i b) ∧ r a b) ∨
      (r i a ∧ ¬ r i b ∧ r i a ∧ r j b) ∨
      (r i b ∧ ¬ r i a ∧ r i b ∧ r j a)) ↔ mergedClasses r i j a b := by
  have hSame : r a b → (r i a ↔ r i b) :=
    fun h => ⟨fun h' => he.trans h' h, fun h' => he.trans h' (he.symm h)⟩
  have hDisj (z : α) : ¬ (r i z ∧ r j z) :=
    fun h => hij (he.trans h.1 (he.symm h.2))
  have ha := hDisj a
  have hb := hDisj b
  unfold mergedClasses
  tauto

theorem gluedPair_realizes {α V : Type} [Fintype α] [Fintype V] [DecidableEq V]
    {e : α ↪ V} {r : α → α → Prop} (he : Equivalence r) {i j : α} (hij : ¬ r i j)
    {q : CurrentPair V} (hr : realizesClasses e r q) {x y : V}
    (hx : onMarkedPath (currentGraph (q.1 + q.2)) (markedClass e r i) x)
    (hy : onMarkedPath (currentGraph (q.1 + q.2)) (markedClass e r j) y)
    (hxS : x ∉ markedVertices e) (hyS : y ∉ markedVertices e) :
    realizesClasses e (mergedClasses r i j) (gluedPair (component (q.1 + q.2) x) x y q) := by
  let n := q.1 + q.2
  let A := component n x
  have hxi := onMarkedPath_connected hr hx
  have hyj := onMarkedPath_connected hr hy
  have hyA : y ∉ A := fun h =>
    hij ((hr i j).mp ((hxi.trans (mem_component.mp h)).trans (isingConnected_symm hyj)))
  have hcut (a : V) (ha : a ∈ A) (b : V) (hb : b ∉ A) : n s(a, b) = 0 :=
    component_noCross ha hb
  intro a b
  have haS : e a ∈ markedVertices e := (mem_markedVertices e).mpr ⟨a, rfl⟩
  have hbS : e b ∈ markedVertices e := (mem_markedVertices e).mpr ⟨b, rfl⟩
  have eax : e a ≠ x := fun h => hxS (h ▸ haS)
  have eay : e a ≠ y := fun h => hyS (h ▸ haS)
  have ebx : e b ≠ x := fun h => hxS (h ▸ hbS)
  have eby : e b ≠ y := fun h => hyS (h ▸ hbS)
  rw [gluedPair_add]
  change IsingConnected Finset.univ (gluedCurrent A x y n) (e a) (e b) ↔ _
  refine (gluedCurrent_connected A n hyA hcut eax eay ebx eby).trans ?_
  have hA (a' : α) : e a' ∈ A ↔ r i a' := component_marked_iff hr hxi a'
  have hX (a' : α) : IsingConnected Finset.univ n (e a') x ↔ r i a' :=
    ⟨fun h => (hr i a').mp (hxi.trans (isingConnected_symm h)),
      fun h => (isingConnected_symm ((hr i a').mpr h)).trans hxi⟩
  have hY (a' : α) : IsingConnected Finset.univ n y (e a') ↔ r j a' :=
    ⟨fun h => (hr j a').mp (hyj.trans h),
      fun h => (isingConnected_symm hyj).trans ((hr j a').mpr h)⟩
  have hAB : IsingConnected Finset.univ n (e a) (e b) ↔ r a b := hr a b
  rw [hA a, hA b, hAB, hX a, hX b, hY a, hY b]
  exact mergedClasses_iff he hij a b

theorem gluedPair_join_paths {α V : Type} [Fintype α] [Fintype V] [DecidableEq V]
    {e : α ↪ V} {r : α → α → Prop} (he : Equivalence r) {i j : α} (hij : ¬ r i j)
    {q : CurrentPair V} (hr : realizesClasses e r q) {x y : V}
    (hx : onMarkedPath (currentGraph (q.1 + q.2)) (markedClass e r i) x)
    (hy : onMarkedPath (currentGraph (q.1 + q.2)) (markedClass e r j) y)
    (hxS : x ∉ markedVertices e) (hyS : y ∉ markedVertices e) :
    let A := component (q.1 + q.2) x
    let Q := gluedPair A x y q
    y ∉ A ∧
      onMarkedPath (currentGraph (Q.1 + Q.2)) (markedClass e r i) x ∧
      onMarkedPath (currentGraph (Q.1 + Q.2)) (markedClass e r j) x ∧
      (∀ z, onMarkedPath (currentGraph (Q.1 + Q.2)) (markedClass e r i) z →
        onMarkedPath (currentGraph (Q.1 + Q.2)) (markedClass e r j) z → z = x) := by
  let n := q.1 + q.2
  let A := component n x
  have hxi := onMarkedPath_connected hr hx
  have hyj := onMarkedPath_connected hr hy
  have hyA : y ∉ A := fun h =>
    hij ((hr i j).mp ((hxi.trans (mem_component.mp h)).trans (isingConnected_symm hyj)))
  have hcut (a : V) (ha : a ∈ A) (b : V) (hb : b ∉ A) : n s(a, b) = 0 :=
    component_noCross ha hb
  have hI : markedClass e r i ⊆ A := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := (mem_markedClass e r i).mp hz
    exact (component_marked_iff hr hxi a).mpr ha
  have hJ : ∀ z ∈ markedClass e r j, z ∉ A ∧ z ≠ y := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := (mem_markedClass e r j).mp hz
    exact ⟨fun h => hij (he.trans ((component_marked_iff hr hxi a).mp h) (he.symm ha)),
      fun h => hyS (h ▸ (mem_markedVertices e).mpr ⟨a, rfl⟩)⟩
  dsimp only
  rw [gluedPair_add]
  exact ⟨hyA, glued_onMarkedPath_left A _ n hcut hI hx,
    glued_onMarkedPath_right A _ n
      (fun h => hxS (markedClass_subset e r j h)) (fun h => hyS (markedClass_subset e r j h))
      (fun z hz => Finset.mem_compl.mpr (hJ z hz).1) hcut hy,
    fun _ => gluedCurrent_unique_join A n hyA _ _ hI hJ⟩

end Phi44.Proofs.GPPSSupport
