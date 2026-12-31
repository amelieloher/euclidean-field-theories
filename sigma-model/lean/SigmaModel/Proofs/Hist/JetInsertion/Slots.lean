module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# HistoryJetInsertion: distinguished slots

The product rule assigns every derivative to the exponential or to one local factor. Grouping
the assignments gives the derivatives of the exponential, a partition of the other derivatives
and distinct slots carrying its parts (P2:L2220–2232).
-/

public section

namespace SigmaModel.HistoryJetInsertion

variable {J : Type*} [Fintype J] [DecidableEq J] {m : ℕ}

/-- The assignment given by the labels of the exponential, a partition of the other labels and
the slots of its parts. -/
private def glue (A : Finset (Fin m)) (P : Finpartition (Finset.univ \ A)) (s : P.parts ↪ J)
    (i : Fin m) : Option J :=
  if h : i ∈ Finset.univ \ A then some (s ⟨P.part i, P.part_mem.mpr h⟩) else none

omit [Fintype J] [DecidableEq J] in
private theorem glue_eq_none {A : Finset (Fin m)} {P : Finpartition (Finset.univ \ A)}
    {s : P.parts ↪ J} {i : Fin m} : glue A P s i = none ↔ i ∈ A := by
  unfold glue
  split
  · next h => simpa using (Finset.mem_sdiff.mp h).2
  · next h => simpa using h

omit [Fintype J] [DecidableEq J] in
private theorem glue_eq_some {A : Finset (Fin m)} {P : Finpartition (Finset.univ \ A)}
    {s : P.parts ↪ J} {i : Fin m} {j : J} :
    glue A P s i = some j ↔ ∃ K : P.parts, s K = j ∧ i ∈ K.1 := by
  constructor
  · intro hi
    unfold glue at hi
    split at hi
    · next h => exact ⟨_, Option.some.inj hi, P.mem_part h⟩
    · exact absurd hi (by simp)
  · rintro ⟨K, rfl, hi⟩
    have h : i ∈ Finset.univ \ A := P.le K.2 hi
    have he : (⟨P.part i, P.part_mem.mpr h⟩ : P.parts) = K :=
      Subtype.ext (P.part_eq_of_mem K.2 hi)
    unfold glue
    rw [dite_eq_left h, he]

omit [Fintype J] in
private theorem glue_fibre {A : Finset (Fin m)} {P : Finpartition (Finset.univ \ A)}
    {s : P.parts ↪ J} (K : P.parts) :
    (Finset.univ.filter fun i => glue A P s i = some (s K)) = K.1 := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, glue_eq_some]
  constructor
  · rintro ⟨K', h, hi⟩
    rwa [s.injective h] at hi
  · exact fun hi => ⟨K, rfl, hi⟩

private theorem glue_prod {M : Type*} [CommMonoid M] (z : J → Finset (Fin m) → M)
    (A : Finset (Fin m)) (P : Finpartition (Finset.univ \ A)) (s : P.parts ↪ J) :
    ∏ j, z j (Finset.univ.filter fun i => glue A P s i = some j) =
      (∏ K : P.parts, z (s K) K.1) * ∏ j ∈ Finset.univ \ Finset.univ.map s, z j ∅ := by
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map s)), mul_comm]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj => ?_)
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun K _ => by rw [glue_fibre]
  · congr 1
    refine Finset.filter_eq_empty_iff.mpr fun i _ hi => (Finset.mem_sdiff.mp hj).2 ?_
    obtain ⟨K, hK, _⟩ := glue_eq_some.mp hi
    exact Finset.mem_map.mpr ⟨K, Finset.mem_univ _, hK⟩

private abbrev Grouping (J : Type*) (m : ℕ) :=
  Σ A : Finset (Fin m), Σ P : Finpartition (Finset.univ \ A), (P.parts ↪ J)

private def glueG (t : Grouping J m) : Fin m → Option J := glue t.1 t.2.1 t.2.2

omit [Fintype J] in
private theorem glueG_injective : Function.Injective (glueG (J := J) (m := m)) := by
  rintro ⟨A, P, s⟩ ⟨A', P', s'⟩ h
  change glue A P s = glue A' P' s' at h
  have hA : A = A' := by
    ext i
    rw [← glue_eq_none (P := P) (s := s), ← glue_eq_none (P := P') (s := s'), h]
  subst hA
  have key : ∀ (Q Q' : Finpartition (Finset.univ \ A)) (u : Q.parts ↪ J) (u' : Q'.parts ↪ J),
      glue A Q u = glue A Q' u' → Q.parts ⊆ Q'.parts := by
    intro Q Q' u u' hq K hK
    obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hK
    have h1 : glue A Q u i = some (u ⟨K, hK⟩) := glue_eq_some.mpr ⟨⟨K, hK⟩, rfl, hi⟩
    rw [hq] at h1
    obtain ⟨K', hK', _⟩ := glue_eq_some.mp h1
    have h2 := glue_fibre (s := u) ⟨K, hK⟩
    rw [hq, ← hK', glue_fibre] at h2
    have h3 : K'.1 = K := h2
    rw [← h3]
    exact K'.2
  have hP : P = P' :=
    Finpartition.ext (Finset.Subset.antisymm (key _ _ _ _ h) (key _ _ _ _ h.symm))
  subst hP
  have hs : s = s' := by
    refine DFunLike.ext _ _ fun K => ?_
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts K.2
    have h1 : glue A P s i = some (s K) := glue_eq_some.mpr ⟨K, rfl, hi⟩
    have h2 : glue A P s' i = some (s' K) := glue_eq_some.mpr ⟨K, rfl, hi⟩
    rw [h, h2] at h1
    exact (Option.some.inj h1).symm
  subst hs
  rfl

private theorem glueG_surjective : Function.Surjective (glueG (J := J) (m := m)) := by
  intro a
  set A : Finset (Fin m) := Finset.univ.filter fun i => a i = none with hA
  set f : J → Finset (Fin m) := fun j => Finset.univ.filter fun i => a i = some j with hf
  have hmemf : ∀ i j, i ∈ f j ↔ a i = some j := fun i j => by simp [f]
  set S : Finset (Finset (Fin m)) := (Finset.univ.filter fun j => (f j).Nonempty).image f
    with hS
  have hSm : ∀ K ∈ S, ∃ j, (f j).Nonempty ∧ f j = K := by
    intro K hK
    obtain ⟨j, hj, h⟩ := Finset.mem_image.mp hK
    exact ⟨j, (Finset.mem_filter.mp hj).2, h⟩
  have hind : S.SupIndep id := by
    refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun K hK L hL hne => ?_
    obtain ⟨j, _, rfl⟩ := hSm K hK
    obtain ⟨k, _, rfl⟩ := hSm L hL
    refine Finset.disjoint_left.mpr fun i h1 h2 => hne ?_
    have e1 := (hmemf i j).mp h1
    have e2 := (hmemf i k).mp h2
    rw [e1] at e2
    rw [Option.some.inj e2]
  have hsup : S.sup id = Finset.univ \ A := by
    ext i
    simp only [Finset.mem_sup, id_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨K, hK, hi⟩ hiA
      obtain ⟨j, _, rfl⟩ := hSm K hK
      have := (Finset.mem_filter.mp hiA).2
      rw [(hmemf i j).mp hi] at this
      exact Option.some_ne_none _ this
    · intro hiA
      rcases hai : a i with _ | j
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩) hiA
      · have hi : i ∈ f j := (hmemf i j).mpr hai
        exact ⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨i, hi⟩⟩, rfl⟩, hi⟩
  have hbot : ⊥ ∉ S := by
    intro h
    obtain ⟨j, hj, he⟩ := hSm _ h
    rw [he] at hj
    exact Finset.not_nonempty_empty hj
  let P : Finpartition (Finset.univ \ A) := ⟨S, hind, hsup, hbot⟩
  have hch : ∀ K : P.parts, ∃ j, (f j).Nonempty ∧ f j = K.1 := fun K => hSm K.1 K.2
  choose u hu using hch
  have huinj : Function.Injective u := by
    intro K L h
    refine Subtype.ext ?_
    rw [← (hu K).2, ← (hu L).2, h]
  refine ⟨⟨A, P, ⟨u, huinj⟩⟩, funext fun i => ?_⟩
  change glue A P ⟨u, huinj⟩ i = a i
  rcases hai : a i with _ | j
  · exact glue_eq_none.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩)
  · have hi : i ∈ f j := (hmemf i j).mpr hai
    have hK : f j ∈ P.parts := Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi⟩⟩, rfl⟩
    refine glue_eq_some.mpr ⟨⟨f j, hK⟩, ?_, hi⟩
    have h1 : i ∈ f (u ⟨f j, hK⟩) := by
      rw [(hu ⟨f j, hK⟩).2]
      exact hi
    have h2 := (hmemf i _).mp h1
    rw [hai] at h2
    exact (Option.some.inj h2).symm

/-- Grouping the assignments of labels to the exponential and to the slots. -/
theorem sum_assignments_eq_sum_slots {M : Type*} [CommSemiring M] (e : Finset (Fin m) → M)
    (z : J → Finset (Fin m) → M) :
    ∑ a : Fin m → Option J, e (Finset.univ.filter fun i => a i = none) *
        ∏ j, z j (Finset.univ.filter fun i => a i = some j) =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        e A * ∑ P : Finpartition (Finset.univ \ A), ∑ s : P.parts ↪ J,
          (∏ K : P.parts, z (s K) K.1) * ∏ j ∈ Finset.univ \ Finset.univ.map s, z j ∅ := by
  rw [Finset.powerset_univ]
  simp only [Finset.mul_sum]
  have h : ∑ t : Grouping J m, e t.1 *
        ((∏ K : t.2.1.parts, z (t.2.2 K) K.1) *
          ∏ j ∈ Finset.univ \ Finset.univ.map t.2.2, z j ∅) =
      ∑ a : Fin m → Option J, e (Finset.univ.filter fun i => a i = none) *
        ∏ j, z j (Finset.univ.filter fun i => a i = some j) := by
    refine Fintype.sum_bijective glueG ⟨glueG_injective, glueG_surjective⟩ _ _ fun t => ?_
    have hA : (Finset.univ.filter fun i => glueG t i = none) = t.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact glue_eq_none
    rw [hA]
    exact congrArg (e t.1 * ·) (glue_prod z t.1 t.2.1 t.2.2).symm
  rw [← h, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun A _ => Fintype.sum_sigma _

end SigmaModel.HistoryJetInsertion
