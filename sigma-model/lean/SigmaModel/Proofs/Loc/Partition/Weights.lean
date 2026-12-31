module

public import SigmaModel.Proofs.Loc.Partition.Readout
public import SigmaModel.Proofs.Loc.Regions.CoverIncidences

/-! The individual label expansion for `LocCoverPartition` (L2897–L2904, L2960). -/

@[expose] public section

noncomputable section

open scoped Classical

namespace SigmaModel.LocPartitionProof

open Finset

variable {G : Type} [AddCommGroup G] {n : ℕ}

abbrev RawKey (G : Type) := Finset G × Finset (EdgeOf G)

def goodKey (T : Periods G) (A : Finset (Finset G)) (k : RawKey G) : Prop :=
  k.2.Nonempty ∧ T.sites k.2 ⊆ k.1 ∧
    ∀ e ∈ k.2, ∃ a ∈ A, e.1 ∈ a ∧ T.tip e ∈ a

def otherRegions (T : Periods G) (A : Finset (Finset G)) (k : RawKey G) : Finset (Finset G) :=
  touches A k.1 \ owners T A k.2

def incidences (T : Periods G) (A : Finset (Finset G)) (l : LocCoverLabel G) :
    Finset (Finset G) :=
  owners T A l.1.2 ∪ l.2.1

def goodLabel (T : Periods G) (A : Finset (Finset G)) (l : LocCoverLabel G) : Prop :=
  goodKey T A l.1 ∧ l.2.2 ⊆ l.2.1 ∧ l.2.1 ⊆ otherRegions T A l.1

def labelClash (l k : LocCoverLabel G) : Prop := ¬ Disjoint l.1.1 k.1.1

def labelValue (T : Periods G) (A : Finset (Finset G))
    (K : WeightFamily ℝ n G) (fill : Finset G → Config G n → Config G n)
    (q : Config G n) (l : LocCoverLabel G) : ℝ :=
  if goodLabel T A l then
    (-1 : ℝ) ^ (l.2.1.card - l.2.2.card) *
      K l.1.1 l.1.2 (field A fill (owners T A l.1.2 ∪ l.2.2) q)
  else 0

def regionTest (T : Periods G) (u : ℝ) (q : Config G n)
    (a : Finset G) (L : Finset (LocCoverLabel G)) : ℝ :=
  if ∀ e, e.1 ∈ a → T.tip e ∈ a →
    (u < ‖T.diff q e‖ ↔ ∃ l ∈ L, e ∈ l.1.2) then 1 else 0

def coversRegions (T : Periods G) (u : ℝ) (q : Config G n)
    (S : Finset (Finset G)) (Γ : Finset (RawKey G)) : Prop :=
  ∀ a ∈ S, ∀ e, e.1 ∈ a → T.tip e ∈ a →
    (u < ‖T.diff q e‖ ↔ ∃ k ∈ Γ, e ∈ k.2)

def rawSelection (T : Periods G) (A S : Finset (Finset G)) (Γ : Finset (RawKey G)) : Prop :=
  (Γ : Set (RawKey G)).PairwiseDisjoint Prod.fst ∧
    ∀ k ∈ Γ, goodKey T A k ∧ owners T A k.2 ⊆ S

theorem owners_touch {T : Periods G} {A : Finset (Finset G)} {k : RawKey G}
    (h : T.sites k.2 ⊆ k.1) : owners T A k.2 ⊆ touches A k.1 := by
  intro a ha
  obtain ⟨ha, e, he, hx, _⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, e.1, mem_inter.mpr
    ⟨hx, h (mem_union_left _ (mem_image_of_mem _ he))⟩⟩

theorem owners_nonempty {T : Periods G} {A : Finset (Finset G)} {k : RawKey G}
    (h : goodKey T A k) : (owners T A k.2).Nonempty := by
  obtain ⟨e, he⟩ := h.1
  obtain ⟨a, ha, hx, hy⟩ := h.2.2 e he
  exact ⟨a, mem_filter.mpr ⟨ha, e, he, hx, hy⟩⟩

theorem goodLabel_touches {T : Periods G} {A : Finset (Finset G)} {l : LocCoverLabel G}
    (h : goodLabel T A l) : incidences T A l ⊆ touches A l.1.1 :=
  union_subset (owners_touch h.1.2.1) (h.2.2.trans sdiff_subset)

theorem goodLabel_vertex [Fintype G] {T : Periods G} {A : Finset (Finset G)}
    {l : LocCoverLabel G} (h : goodLabel T A l) : Sum.inr l ∈ locTreeVertices A := by
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _, h.2.1, ?_, ?_⟩
  · exact h.2.2.trans (sdiff_subset.trans (filter_subset _ _))
  · exact fun a ha => (mem_filter.mp ((h.2.2.trans sdiff_subset) ha)).2

variable [Fintype G]

theorem cover_as_raw {T : Periods G} {K : WeightFamily ℝ n G} {M : ℕ} {u s ω : ℝ}
    (hK : K.IsRegular T M u s ω) {A S : Finset (Finset G)}
    (hd : (A : Set (Finset G)).PairwiseDisjoint id) (hS : S ⊆ A)
    {q r : Config G n} (hlong : ∀ e, u < ‖T.diff r e‖ ↔
      u < ‖T.diff q e‖ ∧ ∃ a ∈ S, e.1 ∈ a ∧ T.tip e ∈ a) :
    T.coverSum K u r =
      ∑ Γ ∈ univ.filter (fun Γ => rawSelection T A S Γ ∧ coversRegions T u q S Γ),
        ∏ k ∈ Γ, K k.1 k.2 r := by
  unfold Periods.coverSum
  apply sum_congr_of_eq_on_inter
  · intro Γ hΓ hn
    by_contra hp
    have hc := (mem_filter.mp hΓ).2
    have hk (k : RawKey G) (hk : k ∈ Γ) := hK.active k.1 k.2 r
      (fun h => hp (prod_eq_zero hk h))
    apply hn
    refine mem_filter.mpr ⟨mem_univ _, ⟨hc.1, ?_⟩, ?_⟩
    · intro k hkg
      refine ⟨⟨(hk k hkg).1, (hk k hkg).2.1, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨a, ha, hx, hy⟩ := ((hlong e).mp ((hk k hkg).2.2.2 e he)).2
        exact ⟨a, hS ha, hx, hy⟩
      · exact (active_owners hK hd hS hlong
          (P := k.1) (J := k.2) (fun h => hp (prod_eq_zero hkg h))).2.trans inter_subset_right
    · intro a ha e hx hy
      have h : u < ‖T.diff r e‖ ↔ u < ‖T.diff q e‖ :=
        (hlong e).trans ⟨And.left, fun he => ⟨he, a, ha, hx, hy⟩⟩
      have hcover := hc.2.2 e
      simp only [mem_filter, mem_univ, true_and] at hcover
      exact h.symm.trans hcover
  · intro Γ hΓ hn
    exfalso
    apply hn
    obtain ⟨_, hs, hc⟩ := mem_filter.mp hΓ
    refine mem_filter.mpr ⟨mem_univ _, hs.1, fun k hk => (hs.2 k hk).1.1, ?_⟩
    intro e
    simp only [mem_filter, mem_univ, true_and]
    rw [hlong]
    constructor
    · rintro ⟨he, a, ha, hx, hy⟩
      exact (hc a ha e hx hy).mp he
    · rintro ⟨k, hk, he⟩
      obtain ⟨a, ha, hx, hy⟩ := (hs.2 k hk).1.2.2 e he
      have haS := (hs.2 k hk).2 (mem_filter.mpr ⟨ha, e, he, hx, hy⟩)
      exact ⟨(hc a haS e hx hy).mpr ⟨k, hk, he⟩, a, haS, hx, hy⟩
  · exact fun _ _ _ => rfl

def decorations (T : Periods G) (A S : Finset (Finset G)) (k : RawKey G) :
    Finset (Finset (Finset G) × Finset (Finset G)) :=
  ((otherRegions T A k ∩ S).powerset).sigma (fun U => U.powerset) |>.image
    (fun p => (p.1, p.2))

omit [Fintype G] in
theorem mem_decorations {T : Periods G} {A S : Finset (Finset G)} {k : RawKey G}
    {p : Finset (Finset G) × Finset (Finset G)} :
    p ∈ decorations T A S k ↔ p.2 ⊆ p.1 ∧ p.1 ⊆ otherRegions T A k ∧ p.1 ⊆ S := by
  constructor
  · intro h
    obtain ⟨⟨U, V⟩, hp, rfl⟩ := mem_image.mp h
    obtain ⟨hU, hV⟩ := mem_sigma.mp hp
    exact ⟨mem_powerset.mp hV, (mem_powerset.mp hU).trans inter_subset_left,
      (mem_powerset.mp hU).trans inter_subset_right⟩
  · intro h
    exact mem_image.mpr ⟨⟨p.1, p.2⟩,
      mem_sigma.mpr ⟨mem_powerset.mpr (subset_inter h.2.1 h.2.2), mem_powerset.mpr h.1⟩,
      Prod.eta _⟩

theorem expand_weight {T : Periods G} {K : WeightFamily ℝ n G} {M : ℕ} {u s ω : ℝ}
    (hK : K.IsRegular T M u s ω) {A S : Finset (Finset G)}
    (hd : (A : Set (Finset G)).PairwiseDisjoint id)
    {fill : Finset G → Config G n → Config G n}
    (hfill : ∀ a ∈ A, ∀ x ∈ a, DependsOn (fun q => fill a q x) (T.locBoundary a))
    (q : Config G n) (k : RawKey G)
    (hk : goodKey T A k) (hS : owners T A k.2 ⊆ S) :
    K k.1 k.2 (field A fill S q) =
      ∑ p ∈ decorations T A S k, labelValue T A K fill q (k, p) := by
  have hread : ∀ a ∈ touches A k.1,
      a ∈ S ↔ a ∈ owners T A k.2 ∪ (otherRegions T A k ∩ S) := by
    intro a ha
    by_cases h : a ∈ owners T A k.2
    · simp [h, hS h]
    · simp [otherRegions, ha, h]
  rw [LocCoverIncidences.proof (fun R => K k.1 k.2 (field A fill R q))
    (owners T A k.2) (otherRegions T A k) S hS
    (weight_readout hK hd hfill k.1 k.2 _ _ hread (fun _ _ => rfl))]
  rw [sum_sigma', decorations, sum_image]
  · refine sum_congr rfl fun p hp => ?_
    have hg : goodLabel T A (k, p.1, p.2) := by
      obtain ⟨hU, hV⟩ := mem_sigma.mp hp
      exact ⟨hk, mem_powerset.mp hV, (mem_powerset.mp hU).trans inter_subset_left⟩
    simp [labelValue, hg]
  · rintro ⟨U, V⟩ _ ⟨U', V'⟩ _ he
    cases he
    rfl

end SigmaModel.LocPartitionProof



