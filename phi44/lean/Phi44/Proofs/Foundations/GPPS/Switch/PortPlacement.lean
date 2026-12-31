module

public import Phi44.Proofs.Foundations.GPPS.Switch.LiftWords
import all Phi44.Proofs.Foundations.GPPS.Lifts.Split
public import Phi44.Proofs.Foundations.GPPS.Switch.Ports
import Mathlib.Data.Fintype.EquivFin
public import Phi44.Proofs.Foundations.GPPS.Switch.LiftOffset

/-! # The microscopic placement of the numbered ports -/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

variable {V : Type} [Encodable V] {U : Finset V} {ghost : Bool}
    {N : ℕ} {n : Current (Option V)}

private noncomputable def toEndpoint (x : V) {y : Option V} {i : ℕ}
    (hi : i < n s(some x, y)) : Endpoints n x :=
  ⟨⟨⟨s(some x, y), Finsupp.mem_support_iff.mpr (by omega)⟩,
    Sym2.mem_mk_left _ _⟩, ⟨i, hi⟩⟩

omit [Encodable V] in
private theorem toEndpoint_other (x : V) (p : Endpoints n x) :
    toEndpoint (n := n) x (y := Sym2.Mem.other p.1.property) (i := p.2.val)
      (by rw [Sym2.other_spec]; exact p.2.isLt) = p := by
  obtain ⟨⟨⟨e, he⟩, hx⟩, i⟩ := p
  let y := Sym2.Mem.other hx
  have heq : s(some x, y) = e := Sym2.other_spec hx
  unfold toEndpoint
  apply Sigma.ext
  · exact Subtype.ext (Subtype.ext heq)
  · exact (Fin.heq_ext_iff (congrArg n heq)).mpr rfl

/-- Identify the enumeration of ports with the incident exterior bond copies
and the internal moment indices. -/
public noncomputable def endpointPortEquiv (hn : Supported U ghost n) (A : Moment V)
    (x : U) : {p // p ∈ portList U n A x} ≃ Endpoints n x.val ⊕ Fin (A x) := by
  classical
  let toFun (p : {p // p ∈ portList U n A x}) : Endpoints n x.val ⊕ Fin (A x) :=
    match p with
    | ⟨.inl (y, i), hp⟩ => .inl (toEndpoint (n := n) x.val (y := y) (i := i) (by
        exact ((mem_portList_external U n A x y i).mp hp).2.2))
    | ⟨.inr i, hp⟩ => .inr ⟨i, (mem_portList_internal U n A x i).mp hp⟩
  let invFun (p : Endpoints n x.val ⊕ Fin (A x)) : {p // p ∈ portList U n A x} :=
    match p with
    | .inl ⟨⟨⟨e, he⟩, hx⟩, i⟩ =>
      let y := Sym2.Mem.other hx
      ⟨.inl (y, i), (mem_portList_external U n A x y i).mpr ⟨by
          have hy := (hn e he).2 y (Sym2.other_mem hx)
          cases hEq : y with
          | none => exact True.intro
          | some z =>
            rw [hEq] at hy
            exact hy,
        Sym2.other_ne (hn e he).1 hx, by rw [Sym2.other_spec]; exact i.isLt⟩⟩
    | .inr i => ⟨.inr i.val, (mem_portList_internal U n A x i).mpr i.isLt⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨⟨y, i⟩ | i, hp⟩
    · apply Subtype.ext
      change Sum.inl (Sym2.Mem.other (Sym2.mem_mk_left (some x.val) y), i) = _
      have h := Sym2.other_spec (Sym2.mem_mk_left (some x.val) y)
      have hy : Sym2.Mem.other (Sym2.mem_mk_left (some x.val) y) = y := by
        rcases Sym2.eq_iff.mp h with h | h
        · exact h.2
        · exact h.2.trans h.1
      rw [hy]
    · rfl
  · rintro (p | i)
    · exact congrArg Sum.inl (toEndpoint_other x.val p)
    · rfl

/-- Put the labels of a single colour into the microscopic block. -/
@[expose] public noncomputable def placedPort (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n)
    (x : U) (p : {p // p ∈ portList U n A x}) : Fin N :=
  match endpointPortEquiv hn A x p with
  | .inl e => siteWord hn w x.val e
  | .inr i => ⟨O x + i.val, by have := hN x x.property; have := i.isLt; omega⟩

/-- The internal label occupies its exact prescribed microscopic slot. -/
public theorem placedPort_internal (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n)
    (x : U) (i : ℕ) (hi : Sum.inr i ∈ portList U n A x) :
    (placedPort hn O A hN w x ⟨.inr i, hi⟩).val = O x + i := by
  unfold placedPort endpointPortEquiv
  rfl

/-- The assigned exterior slot really is an endpoint of that copy. -/
public theorem placedPort_external (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n)
    (x : U) (y : Option V) (i : ℕ) (hi : Sum.inl (y, i) ∈ portList U n A x) :
    ∃ (e : n.support) (j : Fin (n e.val)),
      e.val = s(some x.val, y) ∧ j.val = i ∧
        some (x.val, placedPort hn O A hN w x ⟨.inl (y, i), hi⟩) ∈ (w e j).val := by
  let j := toEndpoint (n := n) x.val ((mem_portList_external U n A x y i).mp hi).2.2
  refine ⟨j.1.val, j.2, rfl, rfl, ?_⟩
  unfold placedPort endpointPortEquiv
  change some (x.val, siteWord hn w x.val j) ∈ (w j.1.val j.2).val
  exact (fiberEquiv_mem (hn _ j.1.val.property).1 (w j.1.val j.2)
    ⟨some x.val, j.1.property⟩ (siteWord hn w x.val j)).mpr rfl

/-- The permitted placements of the exterior labels use precisely the
histogram of exterior endpoints induced by the words. -/
public theorem placed_external_range (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n) (x : U) (i : Fin N) :
    (∃ (y : Option V) (j : ℕ) (h : Sum.inl (y, j) ∈ portList U n A x),
      placedPort hn O A hN w x ⟨.inl (y, j), h⟩ = i) ↔
      0 < histogram (wordEquiv hn w x) i := by
  classical
  have he (e : Endpoints n x.val) : siteWord hn w x.val e = i ↔
      wordEquiv hn w x (portsEquiv hn x.val e) = i := by
    rw [wordEquiv_ports]
  constructor
  · rintro ⟨y, j, hj, hj'⟩
    let e := toEndpoint (n := n) x.val ((mem_portList_external U n A x y j).mp hj).2.2
    unfold placedPort endpointPortEquiv at hj'
    exact Finset.card_pos.mpr ⟨portsEquiv hn x.val e, by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (he e).mp hj'⟩
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h
    let e := (portsEquiv hn x.val).symm j
    have hej := Equiv.apply_symm_apply (portsEquiv hn x.val) j
    have hi : siteWord hn w x.val e = i := (he e).mpr (hej.symm ▸ (by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj :
        wordEquiv hn w x j = i))
    obtain ⟨⟨p, hp'⟩, hp⟩ := (endpointPortEquiv hn A x).surjective (.inl e)
    cases p with
    | inr j =>
      unfold endpointPortEquiv at hp
      contradiction
    | inl z =>
      obtain ⟨y, k⟩ := z
      refine ⟨y, k, hp', ?_⟩
      unfold placedPort
      rw [hp]
      exact hi

/-- The placed local source set consists of the ordinary source interval
together with the exterior endpoints assigned to that site. -/
public theorem placed_range (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n) (x : U) (i : Fin N) :
    (∃ p : {p // p ∈ portList U n A x}, placedPort hn O A hN w x p = i) ↔
      (O x ≤ i.val ∧ i.val < O x + A x) ∨ 0 < histogram (wordEquiv hn w x) i := by
  constructor
  · rintro ⟨⟨⟨y, j⟩ | j, hj⟩, h⟩
    · exact Or.inr ((placed_external_range hn O A hN w x i).mp ⟨y, j, hj, h⟩)
    · have h' := (congrArg Fin.val h).symm.trans (placedPort_internal hn O A hN w x j hj)
      have hj' := (mem_portList_internal U n A x j).mp hj
      exact Or.inl (by omega)
  · rintro (⟨hi₀, hi₁⟩ | hi)
    · let j := i.val - O x
      have hj : j < A x := by dsimp [j]; omega
      let hj' := (mem_portList_internal U n A x j).mpr hj
      refine ⟨⟨.inr j, hj'⟩, Fin.ext ?_⟩
      rw [placedPort_internal]
      exact Nat.add_sub_of_le hi₀
    · obtain ⟨y, j, hj, h⟩ := (placed_external_range hn O A hN w x i).mpr hi
      exact ⟨⟨.inl (y, j), hj⟩, h⟩

private theorem placedPort_on_endpoint (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n)
    (x : U) (e : Endpoints n x.val) :
    placedPort hn O A hN w x ((endpointPortEquiv hn A x).symm (.inl e)) =
      siteWord hn w x.val e := by
  unfold placedPort
  rw [Equiv.apply_symm_apply]

/-- At fixed injective placements, the marks and the exterior endpoints do
not coincide, and the exterior endpoint counts are zero or one. -/
public theorem placed_port_charge (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n) (x : U)
    (hi : Function.Injective (placedPort hn O A hN w x)) (i : Fin N) :
    histogram (wordEquiv hn w x) i ≤ 1 ∧
      (O x ≤ i.val ∧ i.val < O x + A x → histogram (wordEquiv hn w x) i = 0) := by
  classical
  have hinj : Function.Injective (wordEquiv hn w x) := by
    intro a b hab
    let e := (portsEquiv hn x.val).symm
    have hh := hi (show placedPort hn O A hN w x ((endpointPortEquiv hn A x).symm (.inl (e a))) =
        placedPort hn O A hN w x ((endpointPortEquiv hn A x).symm (.inl (e b))) by
      rw [placedPort_on_endpoint, placedPort_on_endpoint, ← wordEquiv_ports hn w x (e a),
        ← wordEquiv_ports hn w x (e b)]
      simpa only [e, Equiv.apply_symm_apply] using hab)
    exact e.injective (Sum.inl.inj ((endpointPortEquiv hn A x).symm.injective hh))
  refine ⟨?_, fun hm => ?_⟩
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' : wordEquiv hn w x a = i := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ha
    have hb' : wordEquiv hn w x b = i := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hb
    exact hinj (ha'.trans hb'.symm)
  · by_contra hpos
    obtain ⟨y, j, hj, hx⟩ := (placed_external_range hn O A hN w x i).mpr (Nat.pos_of_ne_zero hpos)
    have hmark : i.val - O x < A x := by omega
    have hmark' := (mem_portList_internal U n A x _).mpr hmark
    have hx' : placedPort hn O A hN w x ⟨.inr (i.val - O x), hmark'⟩ = i := by
      apply Fin.ext
      rw [placedPort_internal, Nat.add_sub_of_le hm.1]
    have he := congrArg Subtype.val (hi (hx.trans hx'.symm))
    contradiction

/-- Under an injective placement, the source condition of the assembled
current is precisely the parity condition in each complete block with all
its ports marked. -/
public theorem packWord_offset_sources (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n)
    (hi : ∀ x : U, Function.Injective (placedPort hn O A hN w x))
    (r : U → Current (Fin N)) :
    HasOffsetSources U O A (packWord hn r w) ↔ ∀ (x : U) (i : Fin N),
      Odd (degree (r x) i) ↔ ∃ p : {p // p ∈ portList U n A x}, placedPort hn O A hN w x p = i := by
  have hlocal (x : U) (i : Fin N) :
      (Odd (degree (packWord hn r w) (Lifts.inBlock x.val i)) ↔
        O x ≤ i.val ∧ i.val < O x + A x) ↔
      (Odd (degree (r x) i) ↔ ∃ p : {p // p ∈ portList U n A x}, placedPort hn O A hN w x p = i) := by
    rw [packWord_degree hn r w x i, placed_range hn O A hN w x i]
    obtain ⟨hle, hzero⟩ := placed_port_charge hn O A hN w x (hi x) i
    by_cases hmark : O x ≤ i.val ∧ i.val < O x + A x
    · simp [hmark, hzero hmark]
    · have hcases : histogram (wordEquiv hn w x) i = 0 ∨ histogram (wordEquiv hn w x) i = 1 :=
        by omega
      rcases hcases with h₀ | h₁
      · simp [*, Nat.odd_iff]
      · simp only [hmark, h₁, false_or, iff_false, Nat.odd_iff, zero_lt_one, iff_true]
        omega
  constructor
  · intro h x i
    exact (hlocal x i).mp ((h x i).trans (and_iff_right x.property))
  · intro h x i
    by_cases hx : x ∈ U
    · exact ((hlocal ⟨x, hx⟩ i).mpr (h ⟨x, hx⟩ i)).trans (and_iff_right hx).symm
    · have hz := packWord_degree_outside hn r w hx i
      simp only [Lifts.inBlock] at hz
      simp [hz, hx]

/-- The good-lift condition is characterized by injectivity of the single
colour's placement once its ordinary source parity is fixed. -/
public theorem packWord_good_iff_placement (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n)
    (r : U → Current (Fin N)) (hr : HasOffsetSources U O A (packWord hn r w)) :
    IsGoodLift (packWord hn r w) ↔ ∀ x : U, Function.Injective (placedPort hn O A hN w x) := by
  classical
  have he (x : U) (i : Fin N) : (packWord hn r w).sum
      (fun e k => if Lifts.inBlock x.val i ∈ e ∧ ¬ (e.map blockSite).IsDiag then k else 0) =
      histogram (wordEquiv hn w x) i := by
    unfold packWord
    rw [ext_pack hn]
    exact extDegree_word hn w x i
  constructor
  · intro h x
    have hc (i : Fin N) : histogram (wordEquiv hn w x) i ≤ 1 ∧
        (O x ≤ i.val ∧ i.val < O x + A x → histogram (wordEquiv hn w x) i = 0) := by
      have hh := h x.val i
      let d := (packWord hn r w).sum
        (fun e k => if Lifts.inBlock x.val i ∈ e ∧ ¬ (e.map blockSite).IsDiag then k else 0)
      change d ≤ 1 ∧ (Odd (degree (packWord hn r w) (some (x.val, i))) → d = 0) at hh
      have hEq : d = histogram (wordEquiv hn w x) i := he x i
      rw [hEq] at hh
      exact ⟨hh.1, fun hi => hh.2 ((hr x i).mpr ⟨x.property, hi⟩)⟩
    have hinj : Function.Injective (wordEquiv hn w x) := by
      intro j k h
      have hh := (hc (wordEquiv hn w x j)).1
      apply Finset.card_le_one.mp hh j ?_ k ?_
      · simp
      · simp [h]
    let e := endpointPortEquiv hn A x
    suffices Function.Injective (placedPort hn O A hN w x ∘ e.symm) from
      fun _ _ h => e.injective (this (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h))
    have hi (i : Fin (A x)) : placedPort hn O A hN w x (e.symm (.inr i)) =
        ⟨O x + i.val, by have := hN x x.property; have := i.isLt; omega⟩ := by
      unfold placedPort
      change (match e (e.symm (.inr i)) with
        | .inl a => siteWord hn w x.val a
        | .inr j => ⟨O x + j.val, _⟩) = _
      rw [Equiv.apply_symm_apply]
    have hdis (a : Endpoints n x.val) (i : Fin (A x)) :
        placedPort hn O A hN w x (e.symm (.inl a)) ≠ placedPort hn O A hN w x (e.symm (.inr i)) := by
      rw [placedPort_on_endpoint, hi]
      intro hh
      let k : Fin N := ⟨O x + i.val, by have := hN x x.property; have := i.isLt; omega⟩
      have hzero := (hc k).2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
      have hp : 0 < histogram (wordEquiv hn w x) k := by
        apply Finset.card_pos.mpr
        exact ⟨portsEquiv hn x.val a, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
          wordEquiv_ports] using hh⟩
      exact hp.ne' hzero
    rintro (a | i) (b | j) hab
    · simp only [Function.comp_apply, e, placedPort_on_endpoint, ← wordEquiv_ports hn w x] at hab
      exact congrArg Sum.inl ((portsEquiv hn x.val).injective (hinj hab))
    · exact (hdis a j hab).elim
    · exact (hdis b i hab.symm).elim
    · simp only [Function.comp_apply, hi] at hab
      exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab)))
  · intro h x i
    by_cases hx : x ∈ U
    · let u : U := ⟨x, hx⟩
      have hh := placed_port_charge hn O A hN w u (h u) i
      let d := (packWord hn r w).sum
        (fun e k => if Lifts.inBlock u.val i ∈ e ∧ ¬ (e.map blockSite).IsDiag then k else 0)
      change d ≤ 1 ∧ (Odd (degree (packWord hn r w) (some (x, i))) → d = 0)
      have hEq : d = histogram (wordEquiv hn w u) i := he u i
      rw [hEq]
      exact ⟨hh.1, fun h => hh.2 ((hr x i).mp h).2⟩
    · have hp : (packWord hn r w).sum
          (fun e k => if some (x, i) ∈ e ∧ ¬ (e.map blockSite).IsDiag then k else 0) = 0 := by
        change (packWord hn r w).sum
          (fun e k => if Lifts.inBlock x i ∈ e ∧ ¬ (e.map blockSite).IsDiag then k else 0) = 0
        unfold packWord
        rw [ext_pack hn]
        exact extDegree_outside hn _ hx i
      simp [hp]

/-- The port with the other site and copy number of an incident exterior
bond maps to its assigned microscopic endpoint. -/
public theorem placement_of_incident_copy (hn : Supported U ghost n)
    (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N) (w : Words N n)
    (x : U) (e : n.support) (i : Fin (n e.val)) (hx : some x.val ∈ e.val) :
    ∃ hp : Sum.inl (Sym2.Mem.other hx, i.val) ∈ portList U n A x,
      placedPort hn O A hN w x ⟨.inl (Sym2.Mem.other hx, i.val), hp⟩ =
        siteWord hn w x.val ⟨⟨e, hx⟩, i⟩ := by
  let ep : Endpoints n x.val := ⟨⟨e, hx⟩, i⟩
  let p := (endpointPortEquiv hn A x).symm (.inl ep)
  have he : p.val = .inl (Sym2.Mem.other hx, i.val) := by
    unfold p endpointPortEquiv
    rfl
  refine ⟨he ▸ p.property, ?_⟩
  have hh : (⟨.inl (Sym2.Mem.other hx, i.val), he ▸ p.property⟩ :
      {p // p ∈ portList U n A x}) = p := Subtype.ext he.symm
  rw [hh]
  exact placedPort_on_endpoint hn O A hN w x ep

omit [Encodable V] in
/-- Membership of a microscopic ordinary point in the assigned bond
identifies its microscopic index with the endpoint selected by that copy. -/
public theorem incident_copy_index (hn : Supported U ghost n) (w : Words N n)
    (x : V) (e : n.support) (j : Fin (n e.val)) (i : Fin N)
    (hi : some (x, i) ∈ (w e j).val) :
    ∃ hx : some x ∈ e.val, siteWord hn w x ⟨⟨e, hx⟩, j⟩ = i := by
  have hx : some x ∈ e.val := (w e j).property ▸ Sym2.mem_map.mpr ⟨_, hi, rfl⟩
  exact ⟨hx, (fiberEquiv_mem (hn e.val e.property).1 (w e j) ⟨some x, hx⟩ i).mp hi⟩

end Phi44.Proofs.GPPS.Switch
