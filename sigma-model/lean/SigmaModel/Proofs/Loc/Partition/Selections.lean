module

public import SigmaModel.Proofs.Loc.Partition.Weights
public import SigmaModel.Proofs.Loc.Partition.Components

/-! From decorated labels to the finite partition sum for `LocCoverPartition` (L2897–L2909). -/

public section

noncomputable section

open scoped Classical

local instance (priority := 2000) {X : Type} : DecidableEq X :=
  fun a b => Classical.propDecidable (a = b)

namespace SigmaModel.LocPartitionProof

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

def labelSelection (T : Periods G) (A S : Finset (Finset G)) (L : Finset (LocCoverLabel G)) :=
  (∀ l ∈ L, goodLabel T A l ∧ incidences T A l ⊆ S) ∧
    (L : Set (LocCoverLabel G)).Pairwise fun l l' => ¬ labelClash l l'

omit [Fintype G] in
private theorem label_key_nonempty {T : Periods G} {A : Finset (Finset G)} {l : LocCoverLabel G}
    (h : goodLabel T A l) : l.1.1.Nonempty := by
  obtain ⟨e, he⟩ := h.1.1
  exact ⟨e.1, h.1.2.1 (mem_union_left _ (mem_image_of_mem _ he))⟩

omit [Fintype G] in
private theorem key_injective {T : Periods G} {A S : Finset (Finset G)}
    {L : Finset (LocCoverLabel G)} (hL : labelSelection T A S L) :
    Set.InjOn Prod.fst (L : Set (LocCoverLabel G)) := by
  intro l hl k hk he
  by_contra hn
  have hd : Disjoint l.1.1 k.1.1 := not_not.mp (hL.2 hl hk hn)
  obtain ⟨x, hx⟩ := label_key_nonempty (hL.1 l hl).1
  exact disjoint_left.mp hd hx (congrArg Prod.fst he ▸ hx)

private def decorate (Γ : Finset (RawKey G))
    (f : (k : RawKey G) → k ∈ Γ → Finset (Finset G) × Finset (Finset G)) :
    Finset (LocCoverLabel G) :=
  Γ.attach.image (fun k => (k.val, f k.val k.property))

omit [AddCommGroup G] [Fintype G] in
private theorem mem_decorate {Γ : Finset (RawKey G)}
    {f : (k : RawKey G) → k ∈ Γ → Finset (Finset G) × Finset (Finset G)} {l : LocCoverLabel G} :
    l ∈ decorate Γ f ↔ ∃ k, ∃ hk : k ∈ Γ, (k, f k hk) = l := by
  simp [decorate, Subtype.exists]

omit [AddCommGroup G] [Fintype G] in
private theorem image_decorate (Γ : Finset (RawKey G))
    (f : (k : RawKey G) → k ∈ Γ → Finset (Finset G) × Finset (Finset G)) :
    (decorate Γ f).image Prod.fst = Γ := by
  ext k
  simp only [mem_image, mem_decorate]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact hj
  · intro hk
    exact ⟨(k, f k hk), ⟨k, hk, rfl⟩, rfl⟩

omit [Fintype G] in
private theorem selection_decorate {T : Periods G} {A S : Finset (Finset G)}
    {Γ : Finset (RawKey G)} (hΓ : rawSelection T A S Γ)
    {f : (k : RawKey G) → k ∈ Γ → Finset (Finset G) × Finset (Finset G)}
    (hf : f ∈ Γ.pi (decorations T A S)) :
    labelSelection T A S (decorate Γ f) := by
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := mem_decorate.mp hl
    obtain ⟨hgood, hS⟩ := hΓ.2 k hk
    obtain ⟨hV, hU, hUS⟩ := mem_decorations.mp (mem_pi.mp hf k hk)
    refine ⟨⟨hgood, hV, hU⟩, fun a ha => ?_⟩
    simp only [incidences, mem_union] at ha
    exact ha.elim (fun h => hS h) (fun h => hUS h)
  · intro l hl l' hl' hn
    obtain ⟨k, hk, rfl⟩ := mem_decorate.mp hl
    obtain ⟨k', hk', rfl⟩ := mem_decorate.mp hl'
    have hne : k ≠ k' := fun h => hn (by subst k'; rfl)
    exact not_not.mpr (hΓ.1 hk hk' hne)

omit [Fintype G] in
private theorem raw_of_labelSelection {T : Periods G} {A S : Finset (Finset G)}
    {L : Finset (LocCoverLabel G)} (hL : labelSelection T A S L) :
    rawSelection T A S (L.image Prod.fst) := by
  constructor
  · intro k hk j hj hn
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hj
    exact not_not.mp (hL.2 hl hl' (fun h => hn (congrArg Prod.fst h)))
  · intro k hk
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    refine ⟨(hL.1 l hl).1.1, fun a ha => (hL.1 l hl).2 ?_⟩
    simp only [incidences, mem_union]
    exact Or.inl ha

private theorem sum_decoration (T : Periods G) (A S : Finset (Finset G))
    (good : Finset (RawKey G) → Prop) (val : LocCoverLabel G → ℝ) :
    (∑ Γ ∈ univ.filter (fun Γ => rawSelection T A S Γ ∧ good Γ),
      ∏ k ∈ Γ, ∑ p ∈ decorations T A S k, val (k, p)) =
    ∑ L ∈ univ.filter (fun L => labelSelection T A S L ∧ good (L.image Prod.fst)),
      ∏ l ∈ L, val l := by
  simp_rw [prod_sum]
  rw [sum_sigma']
  refine sum_nbij (fun p => decorate p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨Γ, f⟩ hp
    obtain ⟨hΓ, hf⟩ := mem_sigma.mp hp
    obtain ⟨_, hr, hg⟩ := mem_filter.mp hΓ
    exact mem_filter.mpr ⟨mem_univ _, selection_decorate hr hf,
      (image_decorate Γ f).symm ▸ hg⟩
  · rintro ⟨Γ, f⟩ _ ⟨Γ', f'⟩ _ he
    have hΓ : Γ = Γ' := (image_decorate Γ f).symm.trans
      ((congrArg (image Prod.fst) he).trans (image_decorate Γ' f'))
    subst Γ'
    congr 1
    funext k hk
    change decorate Γ f = decorate Γ f' at he
    have he' : (k, f k hk) ∈ decorate Γ f' := he ▸ mem_decorate.mpr ⟨k, hk, rfl⟩
    obtain ⟨j, hj, h⟩ := mem_decorate.mp he'
    have heq : j = k := congrArg Prod.fst h
    subst j
    exact (congrArg Prod.snd h).symm
  · intro L hL
    obtain ⟨_, hsel, hg⟩ := mem_filter.mp hL
    let Γ := L.image Prod.fst
    have hpick (k : RawKey G) (hk : k ∈ Γ) := mem_image.mp hk
    let f (k : RawKey G) (hk : k ∈ Γ) := ((hpick k hk).choose).2
    have hf (k : RawKey G) (hk : k ∈ Γ) : (k, f k hk) ∈ L := by
      obtain ⟨hl, he⟩ := (hpick k hk).choose_spec
      change ((hpick k hk).choose : LocCoverLabel G).1 = k at he
      exact (Prod.ext he rfl : (hpick k hk).choose = (k, f k hk)) ▸ hl
    refine ⟨⟨Γ, f⟩, mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, raw_of_labelSelection hsel, hg⟩, mem_pi.mpr (fun k hk => ?_)⟩, ?_⟩
    · obtain ⟨hl, hs⟩ := hsel.1 _ (hf k hk)
      refine mem_decorations.mpr ⟨hl.2.1, hl.2.2, fun a ha => hs ?_⟩
      simp only [incidences, mem_union]
      exact Or.inr ha
    · ext l
      rw [mem_decorate]
      refine ⟨fun ⟨k, hk, h⟩ => h ▸ hf k hk, fun hl => ?_⟩
      have hk : l.1 ∈ Γ := mem_image_of_mem _ hl
      exact ⟨l.1, hk, key_injective hsel (hf l.1 hk) hl rfl⟩
  · rintro ⟨Γ, f⟩ _
    change (∏ k ∈ Γ.attach, val (k.val, f k.val k.property)) = _
    rw [decorate, prod_image]
    exact fun _ _ _ _ h => Subtype.ext (congrArg Prod.fst h)

theorem cover_as_labels {T : Periods G} {K : WeightFamily ℝ n G} {M : ℕ} {u s ω : ℝ}
    (hK : K.IsRegular T M u s ω) {A S : Finset (Finset G)}
    (hd : (A : Set (Finset G)).PairwiseDisjoint id) (hS : S ⊆ A)
    {fill : Finset G → Config G n → Config G n}
    (hfill : ∀ a ∈ A, ∀ x ∈ a, DependsOn (fun q => fill a q x) (T.locBoundary a))
    {q : Config G n} (hlong : ∀ e, u < ‖T.diff (field A fill S q) e‖ ↔
      u < ‖T.diff q e‖ ∧ ∃ a ∈ S, e.1 ∈ a ∧ T.tip e ∈ a) :
    locRegionCover T K u A fill q S =
      ∑ L ∈ univ.filter (fun L => labelSelection T A S L ∧
        coversRegions T u q S (L.image Prod.fst)), ∏ l ∈ L, labelValue T A K fill q l := by
  change T.coverSum K u (field A fill S q) = _
  rw [cover_as_raw hK hd hS hlong, ← sum_decoration]
  refine sum_congr rfl (fun Γ hΓ => prod_congr rfl fun k hk => ?_)
  obtain ⟨hgood, hsub⟩ := (mem_filter.mp hΓ).2.1.2 k hk
  exact expand_weight hK hd hfill q k hgood hsub

omit [Fintype G] in
private theorem mass_on_selection (T : Periods G) (u : ℝ) (q : Config G n)
    {A S : Finset (Finset G)} (hS : S ⊆ A) (val : LocCoverLabel G → ℝ)
    (L : Finset (LocCoverLabel G)) :
    componentMass (incidences T A) val (regionTest T u q) (S.disjSum L) =
      if coversRegions T u q S (L.image Prod.fst) then ∏ l ∈ L, val l else 0 := by
  unfold componentMass
  rw [prod_disjSum]
  simp only [toRight_disjSum]
  have ht (a : Finset G) (ha : a ∈ S) :
      regionTest T u q a (L.filter fun l => a ∈ incidences T A l) =
      if ∀ e, e.1 ∈ a → T.tip e ∈ a →
        (u < ‖T.diff q e‖ ↔ ∃ k ∈ L.image Prod.fst, e ∈ k.2) then 1 else 0 := by
    unfold regionTest
    congr 1
    apply propext
    refine forall_congr' fun e => imp_congr_right fun hx => imp_congr_right fun hy => ?_
    apply iff_congr Iff.rfl
    constructor
    · rintro ⟨l, hl, he⟩
      exact ⟨l.1, mem_image_of_mem _ (mem_filter.mp hl).1, he⟩
    · rintro ⟨k, hk, he⟩
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
      refine ⟨l, mem_filter.mpr ⟨hl, ?_⟩, he⟩
      simp only [incidences, mem_union]
      exact Or.inl (mem_filter.mpr ⟨hS ha, e, he, hx, hy⟩)
  by_cases hc : coversRegions T u q S (L.image Prod.fst)
  · rw [ite_eq_left hc]
    rw [prod_congr (g := fun _ => (1 : ℝ)) rfl (fun a ha => by rw [ht a ha, ite_eq_left (hc a ha)])]
    simp
  · rw [ite_eq_right hc]
    have hn : ∃ a ∈ S, ¬ ∀ e, e.1 ∈ a → T.tip e ∈ a →
        (u < ‖T.diff q e‖ ↔ ∃ k ∈ L.image Prod.fst, e ∈ k.2) := by
      by_contra h
      exact hc (fun a ha => by by_contra he; exact h ⟨a, ha, he⟩)
    obtain ⟨a, ha, hnot⟩ := hn
    rw [prod_eq_zero ha (by rw [ht a ha, ite_eq_right hnot]), zero_mul]

theorem label_sum_as_components {T : Periods G} {A S : Finset (Finset G)} (hS : S ⊆ A)
    (K : WeightFamily ℝ n G) (u : ℝ) (fill : Finset G → Config G n → Config G n)
    (q : Config G n) :
    (∑ L ∈ univ.filter (fun L => labelSelection T A S L ∧
      coversRegions T u q S (L.image Prod.fst)), ∏ l ∈ L, labelValue T A K fill q l) =
      locPartitionSum (fun U => ∑ D ∈ univ.filter
        (fun D : Finset (LocTreeVertex G) => D.toLeft = U),
        componentCoeff (incidences T A) labelClash (labelValue T A K fill q)
          (regionTest T u q) D) S := by
  let val := labelValue T A K fill q
  let inc := incidences T A
  let test := regionTest T u q
  have hsym (l k : LocCoverLabel G) : labelClash l k ↔ labelClash k l :=
    not_congr disjoint_comm
  rw [← component_expansion inc labelClash hsym val test]
  symm
  calc
    _ = ∑ L ∈ univ.filter (fun L : Finset (LocCoverLabel G) =>
        (∀ l ∈ L, (inc l).Nonempty ∧ inc l ⊆ S) ∧
          (L : Set (LocCoverLabel G)).Pairwise fun l k => ¬ labelClash l k),
          componentMass inc val test (S.disjSum L) := by
      refine sum_nbij' Finset.toRight (S.disjSum ·) ?_ ?_ ?_ ?_ ?_
      · intro D hD
        obtain ⟨_, hleft, hi, hs⟩ := mem_filter.mp hD
        exact mem_filter.mpr ⟨mem_univ _, fun l hl => ⟨(hi l hl).1, hleft ▸ (hi l hl).2⟩, hs⟩
      · intro L hL
        apply mem_filter.mpr
        refine ⟨mem_univ _, toLeft_disjSum, ?_⟩
        simpa only [toLeft_disjSum, toRight_disjSum, hasIncidences, separatedLabels] using
          (mem_filter.mp hL).2
      · intro D hD
        rw [← (mem_filter.mp hD).2.1, toLeft_disjSum_toRight]
      · exact fun _ _ => toRight_disjSum
      · intro D hD
        rw [← (mem_filter.mp hD).2.1, toLeft_disjSum_toRight]
    _ = _ := by
      let ls := univ.filter (fun L : Finset (LocCoverLabel G) =>
        (∀ l ∈ L, (inc l).Nonempty ∧ inc l ⊆ S) ∧
          (L : Set (LocCoverLabel G)).Pairwise fun l k => ¬ labelClash l k)
      change (∑ L ∈ ls, componentMass inc val test (S.disjSum L)) = _
      have heq : (univ.filter (fun L => labelSelection T A S L ∧
          coversRegions T u q S (L.image Prod.fst))) =
          ls.filter (fun L => (∀ l ∈ L, goodLabel T A l) ∧
            coversRegions T u q S (L.image Prod.fst)) := by
        ext L
        simp only [ls, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨⟨hi, hd⟩, hc⟩ => ⟨⟨fun l hl => ⟨?_, (hi l hl).2⟩, hd⟩,
            fun l hl => (hi l hl).1, hc⟩,
          fun ⟨⟨hi, hd⟩, hg, hc⟩ => ⟨⟨fun l hl => ⟨hg l hl, (hi l hl).2⟩, hd⟩, hc⟩⟩
        obtain ⟨a, ha⟩ := owners_nonempty (hi l hl).1.1
        exact ⟨a, by simp only [inc, incidences, mem_union]; exact Or.inl ha⟩
      rw [heq, sum_filter (s := ls)]
      refine sum_congr rfl fun L _ => ?_
      rw [mass_on_selection T u q hS val L]
      by_cases hg : ∀ l ∈ L, goodLabel T A l
      · split
        · rename_i hc
          rw [ite_eq_left ⟨hg, hc⟩]
        · rename_i hc
          rw [ite_eq_right (fun h => hc h.2)]
      · have hbad : ¬ ((∀ l ∈ L, goodLabel T A l) ∧
            coversRegions T u q S (L.image Prod.fst)) := fun h => hg h.1
        rw [ite_eq_right hbad]
        push Not at hg
        obtain ⟨l, hl, hn⟩ := hg
        have hz : ∏ k ∈ L, val k = 0 := prod_eq_zero hl (by simp [val, labelValue, hn])
        split
        · exact hz
        · rfl

end SigmaModel.LocPartitionProof


