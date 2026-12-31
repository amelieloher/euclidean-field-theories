module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings

/-! # Forgetting the colour of the ports

GPPS Remark 3.9 retains the numbering of the internal marks when moving the
second list of marks to the first current. Forgetting the colours is injective
on the actual points of a graph.
-/

open scoped ENNReal

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

private theorem eq_of_shift_eq {a b i j : ℕ} (c d : Bool)
    (hi : i < (if c then b else a)) (hj : j < (if d then b else a))
    (h : (if c then a else 0) + i = (if d then a else 0) + j) : c = d ∧ i = j := by
  cases c <;> cases d <;> simp at hi hj h ⊢ <;> omega

/-- Concatenating the indices at each site and bond does not identify any
distinct actual vertices. -/
public theorem eraseColour_injective {V : Type} (S : Set V) (ghost : Bool)
    (q : TangledPair V) (A B : Moment V) :
    Set.InjOn (eraseColour q.1.1 A) (tangledGraph S ghost q A B).vertices := by
  intro u hu v hv h
  cases u with
  | none => cases v <;> simp_all [eraseColour]
  | some u =>
    cases v with
    | none => simp [eraseColour] at h
    | some v =>
      obtain ⟨x, c, p⟩ := u
      obtain ⟨y, d, r⟩ := v
      have hxy : x = y := by
        have hh := congrArg (fun z : TangledVertex V (Port V) => z.map Prod.fst) h
        exact Option.some.inj hh
      subst y
      cases p with
      | inl p =>
        cases r with
        | inr _ => simp [eraseColour] at h
        | inl r =>
          obtain ⟨u, i⟩ := p
          obtain ⟨v, j⟩ := r
          change some (x, Sum.inl (u, (if c then q.1.1 s(some x, u) else 0) + i)) =
            some (x, Sum.inl (v, (if d then q.1.1 s(some x, v) else 0) + j)) at h
          obtain ⟨rfl, hcount⟩ := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj (Option.some.inj h)).2)
          change IsGraphVertex S ghost q A B (some (x, c, .inl (u, i))) at hu
          change IsGraphVertex S ghost q A B (some (x, d, .inl (u, j))) at hv
          have hi : i < (if c then q.1.2 s(some x, u) else q.1.1 s(some x, u)) := by
            cases c <;> exact hu.2.2.2
          have hj : j < (if d then q.1.2 s(some x, u) else q.1.1 s(some x, u)) := by
            cases d <;> exact hv.2.2.2
          obtain ⟨rfl, rfl⟩ := eq_of_shift_eq c d hi hj hcount
          rfl
      | inr i =>
        cases r with
        | inl _ => simp [eraseColour] at h
        | inr j =>
          change some (x, Sum.inr ((if c then A x else 0) + i)) =
            some (x, Sum.inr ((if d then A x else 0) + j)) at h
          change IsGraphVertex S ghost q A B (some (x, c, .inr i)) at hu
          change IsGraphVertex S ghost q A B (some (x, d, .inr j)) at hv
          have hcount := Sum.inr.inj (Prod.mk.inj (Option.some.inj h)).2
          obtain ⟨rfl, rfl⟩ := eq_of_shift_eq c d hu.2 hv.2 hcount
          rfl

/-- Erasing colours gives a bijection between the actual vertices. -/
@[expose] public noncomputable def colourEquiv {V : Type} (S : Set V) (ghost : Bool) (q : TangledPair V)
    (A B : Moment V) :
    (tangledGraph S ghost q A B).vertices ≃ (uncolouredGraph S ghost q A B).vertices := by
  let G := tangledGraph S ghost q A B
  exact Equiv.ofBijective (fun u : G.vertices =>
    ⟨eraseColour q.1.1 A u.val, ⟨u.val, u.property, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (eraseColour_injective S ghost q A B
      (Subtype.property _) (Subtype.property _) (congrArg Subtype.val h)),
      fun ⟨_, a, ha, h⟩ => ⟨⟨a, ha⟩, Subtype.ext h⟩⟩

@[simp] public theorem colourEquiv_val {V : Type} (S : Set V) (ghost : Bool) (q : TangledPair V)
    (A B : Moment V) (u : (tangledGraph S ghost q A B).vertices) :
    (colourEquiv S ghost q A B u).val = eraseColour q.1.1 A u.val := rfl

/-- Adjacency survives erasing colours, in both directions. -/
public theorem colourEquiv_adj {V : Type} (S : Set V) (ghost : Bool) (q : TangledPair V)
    (A B : Moment V) (u v : (tangledGraph S ghost q A B).vertices) :
    (tangledGraph S ghost q A B).graph.Adj u v ↔ (uncolouredGraph S ghost q A B).graph.Adj
      (colourEquiv S ghost q A B u) (colourEquiv S ghost q A B v) := by
  let G := tangledGraph S ghost q A B
  let erase := eraseColour q.1.1 A
  have he : Set.InjOn erase G.vertices := eraseColour_injective S ghost q A B
  change G.graph.Adj u v ↔ _ ∧
    ((∃ a b, G.adj a b ∧ erase a = erase u.val ∧ erase b = erase v.val) ∨
     (∃ a b, G.adj a b ∧ erase a = erase v.val ∧ erase b = erase u.val))
  constructor
  · intro h
    exact ⟨fun heq => G.graph.ne_of_adj h ((colourEquiv S ghost q A B).injective heq),
      Or.inl ⟨u.val, v.val, ⟨u.property, v.property, h⟩, rfl, rfl⟩⟩
  · rintro ⟨_, ⟨a, b, ⟨ha, hb, hab⟩, hau, hbv⟩ | ⟨a, b, ⟨ha, hb, hab⟩, hav, hbu⟩⟩
    · have h₁ := he ha u.property hau
      have h₂ := he hb v.property hbv
      have hu : (⟨a, ha⟩ : G.vertices) = u := Subtype.ext h₁
      have hv : (⟨b, hb⟩ : G.vertices) = v := Subtype.ext h₂
      rwa [hu, hv] at hab
    · have h₁ := he ha v.property hav
      have h₂ := he hb u.property hbu
      have hv : (⟨a, ha⟩ : G.vertices) = v := Subtype.ext h₁
      have hu : (⟨b, hb⟩ : G.vertices) = u := Subtype.ext h₂
      rw [hv, hu] at hab
      exact hab.symm

end Phi44.Proofs.GPPS.Switch
