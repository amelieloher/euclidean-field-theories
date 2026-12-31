module

public import Phi44.Proofs.Foundations.GPPS.Mag.EscapeLimit
import all Phi44.Proofs.Foundations.GPPS.Perc.Pairing

/-! # The exterior segment of a ghost path

A ghost path from the source has a last departure from the modified box.
Its succeeding segment crosses each larger fixed shell in the ordinary graph.
-/

open Relation Set

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSPerc Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSCluster

private theorem last_departure {X : Type} {R : X → X → Prop} {S : Set X} {u v : X}
    (h : ReflTransGen R u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ R a b ∧
      ReflTransGen (fun i j => i ∉ S ∧ j ∉ S ∧ R i j) b v := by
  classical
  have hh : (u ∉ S ∧ ReflTransGen (fun i j => i ∉ S ∧ j ∉ S ∧ R i j) u v) ∨
      ∃ a b, a ∈ S ∧ b ∉ S ∧ R a b ∧
        ReflTransGen (fun i j => i ∉ S ∧ j ∉ S ∧ R i j) b v := by
    clear hu
    induction h using ReflTransGen.head_induction_on with
    | refl => exact Or.inl ⟨hv, .refl⟩
    | @head a b hab _ ih =>
      rcases ih with ⟨hb, hp⟩ | he
      · by_cases ha : a ∈ S
        · exact Or.inr ⟨a, b, ha, hb, hab, hp⟩
        · exact Or.inl ⟨ha, hp.head ⟨ha, hb, hab⟩⟩
      · exact Or.inr he
  exact hh.resolve_left fun he => he.1 hu

private theorem first_departure {X : Type} {R : X → X → Prop} {S : Set X} {u v : X}
    (h : ReflTransGen R u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ R a b ∧
      ReflTransGen (fun i j => i ∈ S ∧ j ∈ S ∧ R i j) u a := by
  classical
  have hh : (v ∈ S ∧ ReflTransGen (fun i j => i ∈ S ∧ j ∈ S ∧ R i j) u v) ∨
      ∃ a b, a ∈ S ∧ b ∉ S ∧ R a b ∧
        ReflTransGen (fun i j => i ∈ S ∧ j ∈ S ∧ R i j) u a := by
    clear hv
    induction h with
    | refl => exact Or.inl ⟨hu, .refl⟩
    | @tail a b _ hab ih =>
      rcases ih with ⟨ha, hp⟩ | he
      · by_cases hb : b ∈ S
        · exact Or.inl ⟨hb, hp.tail ⟨ha, hb, hab⟩⟩
        · exact Or.inr ⟨a, b, ha, hb, hab, hp⟩
      · exact Or.inr he
  exact hh.resolve_left fun he => hv he.1

private theorem ghost_neighbour_port {U : Finset Site} {q : TangledPair Site} {A : Moment Site}
    {x : Site} {p : ColouredPort Site}
    (h : (tangledGraph U true q A 0).adj (some (x, p)) none) :
    ∃ c i, p = (c, .inl (none, i)) := by
  obtain ⟨c, (⟨(_ | z), i⟩ | i)⟩ := p
  · exact ⟨c, i, rfl⟩
  · exact h.2.2.2.elim (fun h => False.elim h) (fun h => False.elim h)
  · exact h.2.2.2.elim (fun h => False.elim h) (fun h => False.elim h)

private theorem interior_port {U : Finset Site} {q w : TangledPair Site} {A : Moment Site}
    {s : ℕ} {x : Site} (hx : x ∈ box s) (hA : A x = 0)
    (hI : ∀ (c : Bool) v, (if c then q.1.2 else q.1.1) s(some x, v) ≠ 0 →
      ∃ z ∈ latticeNeighbours x, v = some z)
    (hcounts : ∀ (c : Bool) v, (if c then q.1.2 else q.1.1) s(some x, v) =
      (if c then w.1.2 else w.1.1) s(some x, v))
    {p : ColouredPort Site} (h : IsGraphVertex U true q A 0 (some (x, p))) :
    IsActivePort w x p ∧ some (x, p) ∈ internalPorts (box (s + 1)) := by
  rcases p with ⟨c, (⟨v, i⟩ | i)⟩
  · have hi := h.2.2.2
    obtain ⟨z, hz, rfl⟩ := hI c v (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hi))
    exact ⟨⟨trivial, trivial, h.2.2.1, hcounts c _ ▸ hi⟩, box_mono (Nat.le_succ s) hx,
      neighbour_box_succ hx hz⟩
  · have hi := h.2
    cases c <;> simp [hA] at hi

private theorem outside_adj {U S : Finset Site} {q w : TangledPair Site} {A : Moment Site}
    {x y : Site} {p r : ColouredPort Site}
    (hx : x ∉ S) (hy : y ∉ S)
    (hcounts : ∀ z ∉ S, ∀ (c : Bool) v, (if c then q.1.2 else q.1.1) s(some z, v) =
      (if c then w.1.2 else w.1.1) s(some z, v))
    (hmat : ∀ z ∉ S, q.2 z = w.2 z)
    (hp : IsActivePort w x p) (hr : IsActivePort w y r)
    (h : (tangledGraph U true q A 0).adj (some (x, p)) (some (y, r))) :
    ClusterAdj w (some (x, p)) (some (y, r)) := by
  have hlink (a b : Site) (ha : a ∉ S) (p r : ColouredPort Site) :
      portLink q a p b r ↔ portLink w a p b r := by
    simp only [portLink, hcounts a ha, hmat a ha]
  exact cluster_adj_iff.mpr ⟨hp, hr,
    (some_adj_iff.mp h).2.2.imp (hlink x y hx p r).mp (hlink y x hy r p).mp⟩

private theorem neighbour_step {U : Finset Site} {q : TangledPair Site} {A : Moment Site}
    {x y : Site} {p r : ColouredPort Site} (hne : x ≠ y)
    (hI : ∀ (c : Bool) v, (if c then q.1.2 else q.1.1) s(some x, v) ≠ 0 →
      ∃ z ∈ latticeNeighbours x, v = some z)
    (h : (tangledGraph U true q A 0).adj (some (x, p)) (some (y, r))) :
    y ∈ latticeNeighbours x := by
  rcases (some_adj_iff.mp h).2.2 with (⟨h, _, _⟩ | ⟨c, i, _, _, _, hi⟩) |
    (⟨h, _, _⟩ | ⟨c, i, _, _, _, hi⟩)
  · exact (hne h).elim
  · obtain ⟨z, hz, he⟩ := hI c (some y) (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hi))
    exact Option.some.inj he ▸ hz
  · exact (hne h.symm).elim
  · rw [Sym2.eq_swap] at hi
    obtain ⟨z, hz, he⟩ := hI c (some y) (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hi))
    exact Option.some.inj he ▸ hz

private theorem not_adj_ghost {U : Finset Site} {q : TangledPair Site} {A : Moment Site}
    {x : Site} {p : ColouredPort Site}
    (hI : ∀ (c : Bool) v, (if c then q.1.2 else q.1.1) s(some x, v) ≠ 0 →
      ∃ z ∈ latticeNeighbours x, v = some z) :
    ¬ (tangledGraph U true q A 0).adj (some (x, p)) none := by
  intro h
  obtain ⟨c, i, rfl⟩ := ghost_neighbour_port h
  have hi := h.1.2.2.2
  obtain ⟨_, _, he⟩ := hI c none (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hi))
  cases he

/-- The portion of the old ghost path beyond the modified box is still
present after a change of sources, counts, and tanglings in that box. -/
public theorem ghost_path_escape {U : Finset Site} {q w : TangledPair Site} {A : Moment Site}
    {b s : ℕ} (hbs : b + 1 ≤ s) {x : Site} {p : ColouredPort Site} (hx : x ∈ box b)
    (hA : ∀ z ∉ box b, A z = 0)
    (hI : ∀ z ∈ box (s + 1), ∀ (c : Bool) v,
      (if c then q.1.2 else q.1.1) s(some z, v) ≠ 0 →
      ∃ t ∈ latticeNeighbours z, v = some t)
    (hcounts : ∀ z ∉ box b, ∀ (c : Bool) v, (if c then q.1.2 else q.1.1) s(some z, v) =
      (if c then w.1.2 else w.1.1) s(some z, v))
    (hmat : ∀ z ∉ box b, q.2 z = w.2 z)
    (h : ReflTransGen (tangledGraph U true q A 0).adj (some (x, p)) none) :
    w ∈ shellEscape (box (b + 1)) s := by
  classical
  let G := tangledGraph U true q A 0
  let B := siteLift (↑(box b) : Set Site)
  let C := siteLift (↑(box s) : Set Site)
  let R (u v : ClusterVertex) := u ∉ B ∧ v ∉ B ∧ G.adj u v
  obtain ⟨a, v, ha, hv, hav, hp⟩ := last_departure (S := B) h hx (by simp [B, siteLift])
  rcases a with _ | ⟨a, l⟩
  · exact ha.elim
  have haI := hI a (box_mono (by omega) ha)
  rcases v with _ | ⟨v, j⟩
  · exact (not_adj_ghost haI hav).elim
  have hav' : a ≠ v := fun e => hv (e ▸ ha)
  have hvB : v ∈ box (b + 1) := neighbour_box_succ ha (neighbour_step hav' haI hav)
  obtain ⟨u, t, hu, ht, hut, hpre⟩ :=
    first_departure (S := C) (R := R) hp (box_mono hbs hvB) (by simp [C, siteLift])
  rcases u with _ | ⟨u, k⟩
  · exact hu.elim
  have huI := hI u (box_mono (Nat.le_succ s) hu)
  rcases t with _ | ⟨t, l'⟩
  · exact (not_adj_ghost huI hut.2.2).elim
  have hut' : u ≠ t := fun e => ht (e ▸ hu)
  have htB := neighbour_box_succ hu (neighbour_step hut' huI hut.2.2)
  have htShell : t ∈ boxShell s := Finset.mem_sdiff.mpr ⟨htB, ht⟩
  have base {z : Site} {k : ColouredPort Site} (hz : z ∈ box s) (hzb : z ∉ box b)
      (hk : some (z, k) ∈ G.vertices) :
      IsActivePort w z k ∧ some (z, k) ∈ internalPorts (box (s + 1)) :=
    interior_port hz (hA z hzb) (hI z (box_mono (Nat.le_succ s) hz)) (hcounts z hzb) hk
  have hStep {a b : ClusterVertex} (ha : a ∈ C) (hb : b ∈ C) (hE : R a b) :
      a ∈ internalPorts (box (s + 1)) ∧ b ∈ internalPorts (box (s + 1)) ∧ ClusterAdj w a b := by
    rcases a with _ | ⟨a, p⟩
    · exact ha.elim
    rcases b with _ | ⟨b, r⟩
    · exact hb.elim
    have hp := base ha hE.1 hE.2.2.1
    have hr := base hb hE.2.1 hE.2.2.2.1
    exact ⟨hp.2, hr.2, outside_adj hE.1 hE.2.1 hcounts hmat hp.1 hr.1 hE.2.2⟩
  have hstart := base (box_mono hbs hvB) hv hav.2.1
  have hlast := base hu hut.1 hut.2.2.1
  have htarget : IsActivePort w t l' ∧ some (t, l') ∈ internalPorts (box (s + 1)) := by
    have key (c : Bool) (i : ℕ) (hl : l' = (c, .inl (some u, i))) :
        IsActivePort w t l' ∧ some (t, l') ∈ internalPorts (box (s + 1)) := by
      rw [hl]
      have hport : IsGraphVertex U true q A 0 (some (t, (c, .inl (some u, i)))) :=
        hl ▸ hut.2.2.2.1
      exact ⟨⟨trivial, trivial, hport.2.2.1, hcounts t hut.2.1 c _ ▸ hport.2.2.2⟩,
        htB, box_mono (Nat.le_succ s) hu⟩
    rcases (some_adj_iff.mp hut.2.2).2.2 with (⟨hh, _, _⟩ | ⟨c, i, _, _, hl, _⟩) |
      (⟨hh, _, _⟩ | ⟨c, i, _, hl, _, _⟩)
    · exact (hut' hh).elim
    · exact key c i hl
    · exact (hut' hh.symm).elim
    · exact key c i hl
  have hc : ClusterAdj w (some (u, k)) (some (t, l')) :=
    outside_adj hut.1 hut.2.1 hcounts hmat hlast.1 htarget.1 hut.2.2
  have hh : CurrentConnectedIn (internalPorts (box (s + 1))) w (some (v, j)) (some (t, l')) :=
    ⟨hstart.1, htarget.1, hstart.2, htarget.2,
      (ReflTransGen.mono (fun _ _ h => hStep h.1 h.2.1 h.2.2) _ _ hpre).tail
        ⟨hlast.2, htarget.2, hc⟩⟩
  exact Set.mem_iUnion.mpr ⟨⟨v, hvB⟩, Set.mem_iUnion.mpr ⟨⟨t, htShell⟩, j, l', hh⟩⟩

end Phi44.Proofs.GPPSMag
