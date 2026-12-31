module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings

/-! # The pairing indicator is a graph test

Site-preserving relabelings fixing the numbered marks preserve the pairing
event in GPPS Definition 3.10, including the single possible ghost mark.
-/

open Filter Relation
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

private def inside {V : Type} (U : Finset V) (ghost : Bool) (a : TangledVertex V (Port V)) : Prop :=
  a.elim (ghost = true) (fun u => u.1 ∈ U)

private def step {V : Type} (U : Finset V) (ghost : Bool)
    (G : TangledGraph V (Port V)) (a b : TangledVertex V (Port V)) : Prop :=
  inside U ghost a ∧ inside U ghost b ∧ G.adj a b

private def subStep {V : Type} (U : Finset V) (ghost : Bool)
    (G : TangledGraph V (Port V)) (a b : G.vertices) : Prop :=
  inside U ghost a.val ∧ inside U ghost b.val ∧ G.graph.Adj a b

private theorem to_subStep {V : Type} {U : Finset V} {ghost : Bool}
    {G : TangledGraph V (Port V)} {a b : TangledVertex V (Port V)}
    (h : ReflTransGen (step U ghost G) a b) (ha : a ∈ G.vertices) (hb : b ∈ G.vertices) :
    ReflTransGen (subStep U ghost G) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨hu, hv, hu', hv', hadj⟩ := h
    exact (ih hu').tail ⟨hu, hv, hadj⟩

private theorem to_step {V : Type} {U : Finset V} {ghost : Bool}
    {G : TangledGraph V (Port V)} {a b : G.vertices}
    (h : ReflTransGen (subStep U ghost G) a b) :
    ReflTransGen (step U ghost G) a.val b.val :=
  ReflTransGen.lift Subtype.val
    (fun u v h => ⟨h.1, h.2.1, u.property, v.property, h.2.2⟩) a b h

private theorem have_vertices_of_ne {V : Type} {U : Finset V} {ghost : Bool}
    {G : TangledGraph V (Port V)} {a b : TangledVertex V (Port V)}
    (h : ReflTransGen (step U ghost G) a b) (hne : a ≠ b) : a ∈ G.vertices ∧ b ∈ G.vertices := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail u v _ huv ih =>
    have hv := huv.2.2
    by_cases he : a = u
    · exact ⟨he.symm ▸ hv.choose, hv.choose_spec.choose⟩
    · exact ⟨(ih he).1, hv.choose_spec.choose⟩

private theorem inside_site {V : Type} (U : Finset V) (ghost : Bool)
    (u v : TangledVertex V (Port V)) (h : u.map Prod.fst = v.map Prod.fst) :
    inside U ghost u ↔ inside U ghost v := by
  cases u <;> cases v
  · rfl
  · contradiction
  · contradiction
  · exact Eq.to_iff (congrArg (· ∈ U) (Option.some.inj h))

private theorem fixed_internal {V : Type} {G H : TangledGraph V (Port V)}
    (e : G.vertices ≃ H.vertices)
    (hsite : ∀ u, (e u).val.map Prod.fst = u.val.map Prod.fst)
    (hmark : ∀ u (x : V) (i : ℕ),
      (e u).val = some (x, .inr i) ↔ u.val = some (x, .inr i))
    (u : G.vertices) (v : TangledVertex V (Port V))
    (hv : v = none ∨ ∃ x i, v = some (x, .inr i)) :
    (e u).val = v ↔ u.val = v := by
  rcases hv with rfl | ⟨x, i, rfl⟩
  · have hh (v : TangledVertex V (Port V)) : v.map Prod.fst = none ↔ v = none := by
      cases v <;> simp
    rw [← hh, ← hh, hsite]
  · exact hmark u x i

private theorem conn_transport {V : Type} (U : Finset V) (ghost : Bool)
    (G H : TangledGraph V (Port V)) (e : G.vertices ≃ H.vertices)
    (hsite : ∀ u, (e u).val.map Prod.fst = u.val.map Prod.fst)
    (hmark : ∀ u (x : V) (i : ℕ), (e u).val = some (x, .inr i) ↔ u.val = some (x, .inr i))
    (hadj : ∀ u v, G.graph.Adj u v ↔ H.graph.Adj (e u) (e v))
    {u v : TangledVertex V (Port V)}
    (hu : u = none ∨ ∃ x i, u = some (x, .inr i))
    (hv : v = none ∨ ∃ x i, v = some (x, .inr i))
    (h : ReflTransGen (step U ghost G) u v) : ReflTransGen (step U ghost H) u v := by
  by_cases he : u = v
  · subst v
    exact ReflTransGen.refl
  obtain ⟨huG, hvG⟩ := have_vertices_of_ne h he
  let a : G.vertices := ⟨u, huG⟩
  let b : G.vertices := ⟨v, hvG⟩
  have hsub : ReflTransGen (subStep U ghost G) a b := to_subStep h huG hvG
  have hh : ReflTransGen (subStep U ghost H) (e a) (e b) :=
    ReflTransGen.lift e (fun s t h =>
      ⟨(inside_site U ghost _ _ (hsite s)).mpr h.1,
        (inside_site U ghost _ _ (hsite t)).mpr h.2.1, (hadj s t).mp h.2.2⟩) a b hsub
  have haa := (fixed_internal e hsite hmark a u hu).mpr rfl
  have hbb := (fixed_internal e hsite hmark b v hv).mpr rfl
  have hab := to_step hh
  rwa [haa, hbb] at hab

/-- Adding the pairing indicator to a bounded invariant test preserves
invariance. -/
public theorem graphTest_pairing {V : Type} (U : Finset V) (ghost : Bool) (A B : Moment V)
    (F : TangledGraph V (Port V) → ℝ≥0∞) (hf : IsGraphTest F) :
    by classical exact IsGraphTest (fun G => if TangledPairing U ghost A B G.adj then F G else 0) := by
  classical
  intro G H e hsite hmark hadj
  have hF := hf G H e hsite hmark hadj
  suffices hh : TangledPairing U ghost A B G.adj ↔ TangledPairing U ghost A B H.adj by
    exact if_congr hh hF rfl
  unfold TangledPairing
  dsimp only
  let M : Finset (TangledVertex V (Port V)) :=
    (U.biUnion fun x => (Finset.range (B x)).image (fun i => some (x, Sum.inr (A x + i)))) ∪
      (if ghost = true ∧ Odd (∑ x ∈ U, B x) then {none} else ∅)
  have hM (u : TangledVertex V (Port V)) (hu : u ∈ M) : u = none ∨ ∃ x i, u = some (x, .inr i) := by
    rcases Finset.mem_union.mp hu with hm | hm
    · obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨x, A x + i, rfl⟩
    · by_cases h : ghost = true ∧ Odd (∑ x ∈ U, B x)
      · exact Or.inl (Finset.mem_singleton.mp (by simpa only [ite_eq_left h] using hm))
      · simp [h] at hm
  have hh (u : TangledVertex V (Port V)) (hu : u ∈ M) :
      M.filter (ReflTransGen (step U ghost G) u) = M.filter (ReflTransGen (step U ghost H) u) := by
    ext v
    simp only [Finset.mem_filter]
    refine and_congr_right (fun hv => ⟨conn_transport U ghost G H e hsite hmark hadj (hM u hu) (hM v hv), ?_⟩)
    have hsite' (u : H.vertices) : (e.symm u).val.map Prod.fst = u.val.map Prod.fst := by
      simpa only [Equiv.apply_symm_apply] using (hsite (e.symm u)).symm
    have hmark' (u : H.vertices) (x : V) (i : ℕ) :
        (e.symm u).val = some (x, .inr i) ↔ u.val = some (x, .inr i) := by
      simpa only [Equiv.apply_symm_apply] using (hmark (e.symm u) x i).symm
    have hadj' (u v : H.vertices) :
        H.graph.Adj u v ↔ G.graph.Adj (e.symm u) (e.symm v) := by
      simpa only [Equiv.apply_symm_apply] using (hadj (e.symm u) (e.symm v)).symm
    exact conn_transport U ghost H G e.symm hsite' hmark' hadj' (hM u hu) (hM v hv)
  change (∀ u ∈ M, Even (M.filter (ReflTransGen (step U ghost G) u)).card) ↔
    ∀ u ∈ M, Even (M.filter (ReflTransGen (step U ghost H) u)).card
  exact forall_congr' (fun u => forall_congr' fun hu => by rw [hh u hu])

end Phi44.Proofs.GPPS.Switch
