module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Logic.Equiv.Fintype

/-! # Reassigning occupied slots in a finite product law (HistorySymmetry, P2:L1785, L1864). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel.HistorySymmetry

noncomputable section

variable {J A : Type*} [Fintype J] [DecidableEq J]

/-- The occupied values determine a correspondence between their two addresses. -/
def addressPairs (a b : A → Option J) (γ : J → A) : Finset (J × J) :=
  open Classical in
  Finset.univ.filter fun p => ∃ i, a (γ i) = some p.1 ∧ b (γ i) = some p.2

@[simp] theorem mem_addressPairs (a b : A → Option J) (γ : J → A) (p : J × J) :
    p ∈ addressPairs a b γ ↔ ∃ i, a (γ i) = some p.1 ∧ b (γ i) = some p.2 := by
  simp [addressPairs]

theorem addressPairs_reindex (a b : A → Option J) (γ : J → A) (e : J ≃ J) :
    addressPairs a b (γ ∘ e.symm) = addressPairs a b γ := by
  ext p
  simp only [mem_addressPairs, Function.comp_apply]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨e.symm j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨e j, by simpa only [Equiv.symm_apply_apply] using hj⟩

omit [DecidableEq J] in
theorem addressExtension_exists (P : Finset (J × J))
    (h : Function.Injective (fun p : P => p.val.1) ∧
      Function.Injective (fun p : P => p.val.2)) :
    ∃ e : Equiv.Perm J, ∀ p ∈ P, e p.1 = p.2 := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair _ _ h.1 h.2
  exact ⟨e, fun p hp => he ⟨p, hp⟩⟩

/-- A permutation extending the address correspondence whenever it is one-to-one. -/
def addressPerm (P : Finset (J × J)) : Equiv.Perm J :=
  open Classical in
  if h : Function.Injective (fun p : P => p.val.1) ∧
      Function.Injective (fun p : P => p.val.2) then
    (addressExtension_exists P h).choose
  else Equiv.refl J

theorem addressPerm_spec (P : Finset (J × J))
    (ha : Function.Injective (fun p : P => p.val.1))
    (hb : Function.Injective (fun p : P => p.val.2)) {p : J × J} (hp : p ∈ P) :
    addressPerm P p.1 = p.2 := by
  rw [addressPerm, dite_eq_left (And.intro ha hb)]
  exact (addressExtension_exists P ⟨ha, hb⟩).choose_spec p hp

def scatter (a b : A → Option J) (γ : J → A) : J → A :=
  γ ∘ (addressPerm (addressPairs a b γ)).symm

def UsesAddress (a : A → Option J) (γ : J → A) : Prop :=
  ∀ j k, a (γ j) = some k → j = k

variable [MeasurableSpace A]

omit [DecidableEq J] in
theorem measurePreserving_reindex_const (μ : Measure A) [SigmaFinite μ] (e : Equiv.Perm J) :
    MeasurePreserving (fun γ : J → A => γ ∘ e.symm)
      (Measure.pi fun _ : J => μ) (Measure.pi fun _ : J => μ) := by
  have h (γ : J → A) : MeasurableEquiv.piCongrLeft (fun _ : J => A) e γ = γ ∘ e.symm := by
    funext j
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp
  rw [← funext h]
  exact measurePreserving_piCongrLeft (fun _ => μ) e

private theorem measurable_pairs_fibre {a b : A → Option J}
    (ha : ∀ j, MeasurableSet {u | a u = some j})
    (hb : ∀ j, MeasurableSet {u | b u = some j}) (P : Finset (J × J)) :
    MeasurableSet {γ : J → A | addressPairs a b γ = P} := by
  classical
  simp_rw [Finset.ext_iff, mem_addressPairs]
  refine (Measurable.forall fun p : J × J => ?_).setOf
  refine (Measurable.exists fun i : J => ?_).iff measurable_const
  exact ((ha p.1).preimage (measurable_pi_apply i)).mem.and
    ((hb p.2).preimage (measurable_pi_apply i)).mem

omit [DecidableEq J] in
private theorem measurable_usesAddress {a : A → Option J}
    (ha : ∀ j, MeasurableSet {u | a u = some j}) : MeasurableSet {γ : J → A | UsesAddress a γ} :=
  (Measurable.forall fun j => Measurable.forall fun k =>
    (((ha k).preimage (measurable_pi_apply j)).mem.imp measurable_const)).setOf

theorem measurable_scatter {a b : A → Option J}
    (ha : ∀ j, MeasurableSet {u | a u = some j})
    (hb : ∀ j, MeasurableSet {u | b u = some j}) : Measurable (scatter a b) := by
  classical
  intro S hS
  have h : scatter a b ⁻¹' S = ⋃ P : Finset (J × J),
      {γ | addressPairs a b γ = P} ∩ (fun γ => γ ∘ (addressPerm P).symm) ⁻¹' S := by
    ext γ
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  rw [h]
  exact MeasurableSet.iUnion fun P =>
    (measurable_pairs_fibre ha hb P).inter (hS.preimage (measurable_pi_iff.mpr fun _ =>
      measurable_pi_apply _))

/-- The product law with a common coordinate law is unchanged when occupied values
are moved from one injective assignment of addresses to another. -/
theorem scatter_preserving (μ : Measure A) [SigmaFinite μ] {a b : A → Option J}
    (ha : ∀ j, MeasurableSet {u | a u = some j})
    (hb : ∀ j, MeasurableSet {u | b u = some j}) {G : Set (J → A)} (hG : MeasurableSet G)
    (hinv : ∀ γ (e : Equiv.Perm J), γ ∘ e.symm ∈ G ↔ γ ∈ G)
    (hdom : ∀ γ ∈ G, ∀ j, (a (γ j)).isSome = (b (γ j)).isSome)
    (hleft : ∀ γ ∈ G, ∀ i j k, a (γ i) = some k → a (γ j) = some k → i = j)
    (hright : ∀ γ ∈ G, ∀ i j k, b (γ i) = some k → b (γ j) = some k → i = j) :
    MeasurePreserving (scatter a b)
      ((Measure.pi fun _ : J => μ).restrict (G ∩ {γ | UsesAddress a γ}))
      ((Measure.pi fun _ : J => μ).restrict (G ∩ {γ | UsesAddress b γ})) := by
  classical
  let ν := Measure.pi fun _ : J => μ
  let D := Finset (J × J)
  let fibre (P : D) := {γ : J → A | addressPairs a b γ = P}
  let S (c : A → Option J) (P : D) := G ∩ ({γ | UsesAddress c γ} ∩ fibre P)
  have hS (c : A → Option J) (hc : ∀ j, MeasurableSet {u | c u = some j}) (P : D) :
      MeasurableSet (S c P) :=
    hG.inter ((measurable_usesAddress hc).inter (measurable_pairs_fibre ha hb P))
  have hsplit (c : A → Option J) (hc : ∀ j, MeasurableSet {u | c u = some j}) :
      ν.restrict (G ∩ {γ | UsesAddress c γ}) = Measure.sum fun P => ν.restrict (S c P) := by
    have hU : (G ∩ {γ | UsesAddress c γ}) = ⋃ P, S c P := by
      ext γ
      simp only [Set.mem_inter_iff, Set.mem_iUnion, S, fibre, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨_, h.1, h.2, rfl⟩, by rintro ⟨_, h, hc', _⟩; exact ⟨h, hc'⟩⟩
    rw [hU, Measure.restrict_iUnion ?_ (hS c hc)]
    intro P Q hPQ
    exact Set.disjoint_left.mpr fun γ hP hQ => hPQ (hP.2.2.symm.trans hQ.2.2)
  have hext {γ : J → A} {P : D} (hg : γ ∈ G) (hP : γ ∈ fibre P)
      {p : J × J} (hp : p ∈ P) : addressPerm P p.1 = p.2 := by
    subst P
    apply addressPerm_spec _ _ _ hp
    · intro x y h
      obtain ⟨i, hi, hi'⟩ := (mem_addressPairs a b γ x).mp x.property
      obtain ⟨j, hj, hj'⟩ := (mem_addressPairs a b γ y).mp y.property
      have hf : x.val.1 = y.val.1 := h
      have he := hleft γ hg i j x.val.1 hi (hf ▸ hj)
      subst j
      exact Subtype.ext (Prod.ext h (Option.some.inj (hi'.symm.trans hj')))
    · intro x y h
      obtain ⟨i, hi, hi'⟩ := (mem_addressPairs a b γ x).mp x.property
      obtain ⟨j, hj, hj'⟩ := (mem_addressPairs a b γ y).mp y.property
      have hf : x.val.2 = y.val.2 := h
      have he := hright γ hg i j x.val.2 hi' (hf ▸ hj')
      subst j
      exact Subtype.ext (Prod.ext (Option.some.inj (hi.symm.trans hj)) h)
  have hpre (P : D) : (fun γ : J → A => γ ∘ (addressPerm P).symm) ⁻¹' S b P = S a P := by
    let e := addressPerm P
    ext γ
    change (γ ∘ e.symm ∈ S b P) ↔ γ ∈ S a P
    simp only [S, fibre, Set.mem_inter_iff, Set.mem_ofPred_eq, hinv, addressPairs_reindex]
    refine and_congr_right fun hg => ?_
    refine ⟨fun ⟨h, hP⟩ => ⟨?_, hP⟩, fun ⟨h, hP⟩ => ⟨?_, hP⟩⟩
    · intro j k hj
      have hn : (b (γ j)).isSome = true := by rw [← hdom γ hg j, hj]; rfl
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hn
      have hl' : b (γ j) = some l := hl
      have hpair : (k, l) ∈ P := hP ▸ (mem_addressPairs a b γ (k, l)).mpr ⟨j, hj, hl'⟩
      have he := hext hg hP hpair
      have hh := h (e j) l (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hl')
      exact e.injective (hh.trans he.symm)
    · intro j l hl
      have hl' : b (γ (e.symm j)) = some l := hl
      have hn : (a (γ (e.symm j))).isSome = true := by rw [hdom γ hg, hl']; rfl
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hn
      have hk' : a (γ (e.symm j)) = some k := hk
      have hpair : (k, l) ∈ P :=
        hP ▸ (mem_addressPairs a b γ (k, l)).mpr ⟨e.symm j, hk', hl'⟩
      have he : e k = l := hext hg hP hpair
      rw [← he, ← h _ _ hk', Equiv.apply_symm_apply]
  have hmeas := measurable_scatter ha hb
  refine ⟨hmeas, ?_⟩
  rw [hsplit a ha, Measure.map_sum hmeas.aemeasurable, hsplit b hb]
  congr 1
  funext P
  have hperm : MeasurePreserving (fun γ : J → A => γ ∘ (addressPerm P).symm) ν ν :=
    measurePreserving_reindex_const μ (addressPerm P)
  have hmap := (hperm.restrict_preimage (hS b hb P)).map_eq
  rw [hpre] at hmap
  rw [← hmap]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (hS a ha P)] with γ hγ
  change γ ∘ (addressPerm (addressPairs a b γ)).symm = _
  rw [hγ.2.2]

end

end SigmaModel.HistorySymmetry



