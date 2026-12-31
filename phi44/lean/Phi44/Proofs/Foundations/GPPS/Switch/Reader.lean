module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings

/-! # The microscopic graph used in the switching test

Keep just the marked vertices, exterior endpoints and the optional ghost.
At each ordinary site add the clique on each local connectivity class. An
exterior vertex is named by its microscopic index. Its name is immaterial
to an invariant test.
-/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

/-- Name the ordinary microscopic points by their index, using the internal
port constructor for the first `C x` points. -/
@[expose] public def microLabel {V : Type} {N : ℕ} (C : Moment V) :
    Option (V × Fin N) → TangledVertex V (Port V)
  | none => none
  | some (x, i) => some (x, if i.val < C x then .inr i.val else .inl (none, i.val))

public theorem microLabel_injective {V : Type} {N : ℕ} (C : Moment V) :
    Function.Injective (microLabel (N := N) C) := by
  intro u v h
  cases u with
  | none => cases v <;> simp_all [microLabel]
  | some u =>
    cases v with
    | none => simp [microLabel] at h
    | some v =>
      obtain ⟨x, i⟩ := u
      obtain ⟨y, j⟩ := v
      have hh := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl, hp⟩ := hh
      split at hp <;> split at hp
      · exact congrArg some (Prod.ext rfl (Fin.ext (Sum.inr.inj hp)))
      · contradiction
      · contradiction
      · exact congrArg some (Prod.ext rfl (Fin.ext (Prod.mk.inj (Sum.inl.inj hp)).2))

@[simp] public theorem microLabel_site {V : Type} {N : ℕ} (C : Moment V)
    (u : Option (V × Fin N)) : (microLabel C u).map Prod.fst = blockSite u := by
  cases u <;> rfl

private def inDomain {V : Type} (U : Set V) (ghost : Bool) (x : Option V) : Prop :=
  x.elim (ghost = true) (· ∈ U)

private def bondEdge {V : Type} (n : Current V) (u v : V) : Prop :=
  u ≠ v ∧ 0 < n s(u, v)

/-- Positive inter-block bonds include edges from an ordinary site to the
ghost. -/
public def microExterior {V : Type} {N : ℕ} (q : Current (Option (V × Fin N)))
    (u v : Option (V × Fin N)) : Prop :=
  blockSite u ≠ blockSite v ∧ bondEdge q u v

/-- Positive intrablock bonds do not meet the ghost. -/
public def microInterior {V : Type} {N : ℕ} (q : Current (Option (V × Fin N)))
    (u v : Option (V × Fin N)) : Prop :=
  blockSite u = blockSite v ∧ bondEdge q u v

/-- The kept ordinary points are marks or ends of exterior bonds. The ghost
is kept precisely when it belongs to the domain. -/
public def keptPoints {V : Type} {N : ℕ} (U : Set V) (ghost : Bool) (C : Moment V)
    (q : Current (Option (V × Fin N))) : Set (Option (V × Fin N)) :=
  {u | inDomain U ghost (blockSite u) ∧
    (u.elim True (fun z => z.2.val < C z.1) ∨ ∃ v, microExterior q u v)}

/-- Read the microscopic test graph from the total current. -/
@[expose] public def microReader {V : Type} {N : ℕ} (U : Set V) (ghost : Bool) (C : Moment V)
    (q : Current (Option (V × Fin N))) : TangledGraph V (Port V) :=
  ⟨microLabel C '' keptPoints U ghost C q, SimpleGraph.fromRel fun a b =>
    ∃ u v, microLabel C u = a.val ∧ microLabel C v = b.val ∧
      (Relation.ReflTransGen (microInterior q) u v ∨ microExterior q u v)⟩

/-- Name the actual microscopic points in the reader. -/
@[expose] public noncomputable def microReaderEquiv {V : Type} {N : ℕ} (U : Set V) (ghost : Bool)
    (C : Moment V) (q : Current (Option (V × Fin N))) :
    keptPoints U ghost C q ≃ (microReader U ghost C q).vertices :=
  Equiv.ofBijective (fun u => ⟨microLabel C u.val, ⟨u.val, u.property, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (microLabel_injective C (congrArg Subtype.val h)),
      fun ⟨_, u, hu, he⟩ => ⟨⟨u, hu⟩, Subtype.ext he⟩⟩

@[simp] public theorem microReaderEquiv_val {V : Type} {N : ℕ} (U : Set V) (ghost : Bool)
    (C : Moment V) (q : Current (Option (V × Fin N))) (u : keptPoints U ghost C q) :
    (microReaderEquiv U ghost C q u).val = microLabel C u.val := rfl

private theorem bondEdge_symm {V : Type} {n : Current V} {u v : V} (h : bondEdge n u v) :
    bondEdge n v u :=
  ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩

private theorem exterior_symm {V : Type} {N : ℕ} {q : Current (Option (V × Fin N))}
    {u v} (h : microExterior q u v) : microExterior q v u :=
  ⟨h.1.symm, bondEdge_symm h.2⟩

private theorem interior_connected_symm {V : Type} {N : ℕ}
    {q : Current (Option (V × Fin N))} {u v} (h : Relation.ReflTransGen (microInterior q) u v) :
    Relation.ReflTransGen (microInterior q) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact (Relation.ReflTransGen.single ⟨hab.1.symm, bondEdge_symm hab.2⟩).trans ih

/-- The reader has exactly the undirected clique and bond edges. -/
public theorem microReader_adj {V : Type} {N : ℕ} (U : Set V) (ghost : Bool)
    (C : Moment V) (q : Current (Option (V × Fin N))) (u v : keptPoints U ghost C q) :
    (microReader U ghost C q).graph.Adj
      (microReaderEquiv U ghost C q u) (microReaderEquiv U ghost C q v) ↔
        (u.val ≠ v.val ∧ Relation.ReflTransGen (microInterior q) u.val v.val) ∨
          microExterior q u.val v.val := by
  let e := microReaderEquiv U ghost C q
  change (e u ≠ e v ∧
    ((∃ a b, microLabel C a = microLabel C u.val ∧ microLabel C b = microLabel C v.val ∧
        (Relation.ReflTransGen (microInterior q) a b ∨ microExterior q a b)) ∨
     (∃ a b, microLabel C a = microLabel C v.val ∧ microLabel C b = microLabel C u.val ∧
        (Relation.ReflTransGen (microInterior q) a b ∨ microExterior q a b)))) ↔ _
  constructor
  · intro ⟨hne, hor⟩
    have hu : u.val ≠ v.val := fun h => hne (congrArg e (Subtype.ext h))
    rcases hor with ⟨a, b, hau, hbv, h⟩ | ⟨a, b, hav, hbu, h⟩
    · obtain rfl := microLabel_injective C hau
      obtain rfl := microLabel_injective C hbv
      exact h.elim (fun h => Or.inl ⟨hu, h⟩) Or.inr
    · obtain rfl := microLabel_injective C hav
      obtain rfl := microLabel_injective C hbu
      exact h.elim (fun h => Or.inl ⟨hu, interior_connected_symm h⟩) (fun h => Or.inr (exterior_symm h))
  · rintro (⟨hne, h⟩ | h)
    · exact ⟨fun he => hne (congrArg Subtype.val (e.injective he)),
        Or.inl ⟨u.val, v.val, rfl, rfl, Or.inl h⟩⟩
    · exact ⟨fun he => h.1 (congrArg (fun x => blockSite x.val) (e.injective he)),
        Or.inl ⟨u.val, v.val, rfl, rfl, Or.inr h⟩⟩

end Phi44.Proofs.GPPS.Switch
