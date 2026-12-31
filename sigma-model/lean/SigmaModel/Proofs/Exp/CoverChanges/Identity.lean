module

public import SigmaModel.Proofs.Exp.CoverChanges.Regularity
public import SigmaModel.Proofs.Bg.Polymer.Gas.GasResummation
public import SigmaModel.Proofs.Bg.Polymer.Count.Regroup

/-!
# Finite identity for the changed signed cover (L1743–L1748)

The activated exponent factors meet the original cover. Apply gas resummation and
then regroup joined components by support and assigned bonds.
-/

public section

namespace SigmaModel.CoverChangesProof

open Bg.Polymer Finset
open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G I : Type} [AddCommGroup G]

private noncomputable def padded (a : Selections.CorrKey G) : Finset G :=
  if a.1.Nonempty then a.1 else {0}

private theorem padded_nonempty (a : Selections.CorrKey G) : (padded a).Nonempty := by
  unfold padded
  split <;> simp_all

private theorem key_nonempty_of_weight {K : WeightFamily 𝕜 n G}
    {T : Periods G} {M : ℕ} {u s κ : ℝ} (hK : K.IsRegular T M u s κ)
    {a : Selections.CorrKey G} {V : Config G n} (h : K a.1 a.2 V ≠ 0) :
    a.1.Nonempty := by
  obtain ⟨hJ, hP, _, _⟩ := hK.active a.1 a.2 V h
  obtain ⟨e, he⟩ := hJ
  exact ⟨e.1, hP (mem_union_left _ (mem_image_of_mem _ he))⟩

private def Good (A : Finset (EdgeOf G)) (Γ : Finset (Selections.CorrKey G)) : Prop :=
  (∀ a ∈ Γ, a.1.Nonempty ∧ a.2.Nonempty) ∧ ∀ e, e ∈ A ↔ ∃ a ∈ Γ, e ∈ a.2

omit [AddCommGroup G] in
private theorem pairwise_eq {L : Type} {f g : L → Finset G} {E : Finset L}
    (h : ∀ x ∈ E, f x = g x) : pairwiseDisjoint f E ↔ pairwiseDisjoint g E := by
  constructor <;> intro hh x hx y hy hne
  · rw [← h x hx, ← h y hy]
    exact hh x hx y hy hne
  · rw [h x hx, h y hy]
    exact hh x hx y hy hne

private theorem initial_cover {K : WeightFamily 𝕜 n G} {T : Periods G}
    {M : ℕ} {u s κ : ℝ} (hK : K.IsRegular T M u s κ) [Fintype G] [Fintype I]
    (supp : I → Finset G) (D : I → Config G n → 𝕜)
    (hD : ∀ l V, D l V ≠ 0 → ∃ f ∈ T.bondsIn (supp l), u < ‖T.diff V f‖)
    (V : Config G n) :
    NormedSpace.exp (∑ l, D l V) * T.coverSum K u V =
    ∑ Γ ∈ (univ : Finset (Finset (Selections.CorrKey G))).filter
      (fun Γ => pairwiseDisjoint padded Γ ∧ Good (univ.filter fun e => u < ‖T.diff V e‖) Γ),
      (∏ a ∈ Γ, K a.1 a.2 V) *
        ∏ l ∈ univ.filter (fun l => ∃ a ∈ Γ, ¬ Disjoint (supp l) (padded a)),
          (1 + (NormedSpace.exp (D l V) - 1)) := by
  classical
  let A := univ.filter fun e => u < ‖T.diff V e‖
  unfold Periods.coverSum
  rw [mul_sum, sum_filter, sum_filter]
  apply sum_congr rfl
  intro Γ _
  by_cases hz : (∏ a ∈ Γ, K a.1 a.2 V) = 0
  · split <;> split <;> simp_all
  have hne := prod_ne_zero_iff.mp hz
  have hp := fun a (ha : a ∈ Γ) => key_nonempty_of_weight hK (hne a ha)
  have hpad : ∀ a ∈ Γ, padded a = a.1 := fun a ha => by simp [padded, hp a ha]
  have htest : IsSignedCover A Γ ↔ pairwiseDisjoint padded Γ ∧ Good A Γ := by
    have he := pairwise_eq hpad
    change (pairwiseDisjoint Prod.fst Γ ∧ (∀ a ∈ Γ, a.2.Nonempty) ∧ _) ↔ _
    constructor
    · intro h
      exact ⟨he.mpr h.1, fun a ha => ⟨hp a ha, h.2.1 a ha⟩, h.2.2⟩
    · intro h
      exact ⟨he.mp h.1, fun a ha => (h.2.1 a ha).2, h.2.2⟩
  by_cases hΓ : IsSignedCover A Γ
  · rw [ite_eq_left hΓ, ite_eq_left (htest.mp hΓ), mul_comm (NormedSpace.exp _)]
    simp only [add_sub_cancel]
    rw [NormedSpace.exp_sum]
    congr 1
    symm
    apply prod_subset (filter_subset _ _)
    intro l _ hl
    have hzD : D l V = 0 := by
      by_contra hh
      obtain ⟨e, he, hlong⟩ := hD l V hh
      obtain ⟨a, ha, hea⟩ := (hΓ.2.2 e).mp (mem_filter.mpr ⟨mem_univ _, hlong⟩)
      have hs : e.1 ∈ supp l := (mem_product.mp (mem_filter.mp he).1).1
      have hsite : e.1 ∈ a.1 := (hK.active a.1 a.2 V (hne a ha)).2.1
        (mem_union_left _ (mem_image_of_mem _ hea))
      apply hl
      refine mem_filter.mpr ⟨mem_univ _, a, ha, ?_⟩
      rw [hpad a ha]
      exact not_disjoint_iff.mpr ⟨e.1, hs, hsite⟩
    simp [hzD, NormedSpace.exp_zero]
  · rw [ite_eq_right hΓ, ite_eq_right (fun h => hΓ (htest.mpr h))]

private def JoinedValid (supp : I → Finset G)
    (E : Finset (I ⊕ Selections.CorrKey G)) : Prop :=
  connected (Sum.elim supp Prod.fst) E ∧ pairwiseDisjoint Prod.fst E.toRight ∧
    (∀ l ∈ E.toLeft, ∃ a ∈ E.toRight, ¬ Disjoint (supp l) a.1) ∧
    (∀ a ∈ E.toRight, a.2.Nonempty)

omit [AddCommGroup G] in
private theorem right_nonempty {supp : I → Finset G} {E : Finset (I ⊕ Selections.CorrKey G)}
    (h : JoinedValid supp E) : E.toRight.Nonempty := by
  obtain ⟨⟨x, hx⟩⟩ := h.1.nonempty
  cases x with
  | inl l =>
    obtain ⟨a, ha, _⟩ := h.2.2.1 l (mem_toLeft.mpr hx)
    exact ⟨a, ha⟩
  | inr a => exact ⟨a, mem_toRight.mpr hx⟩

omit [AddCommGroup G] in
private theorem valid_key_nonempty {supp : I → Finset G}
    {E : Finset (I ⊕ Selections.CorrKey G)} (h : JoinedValid supp E)
    (hp : ∀ a ∈ E.toRight, a.1.Nonempty) :
    (joinKey supp E).1.Nonempty ∧ (joinKey supp E).2.Nonempty := by
  unfold joinKey
  obtain ⟨a, ha⟩ := right_nonempty h
  obtain ⟨y, hy⟩ := hp a ha
  exact ⟨⟨y, mem_biUnion.mpr ⟨Sum.inr a, mem_toRight.mp ha, hy⟩⟩,
    (right_nonempty h).biUnion (fun a ha => h.2.2.2 a ha)⟩

omit [AddCommGroup G] in
private theorem connected_eq {L : Type} {f g : L → Finset G} {E : Finset L}
    (h : ∀ x ∈ E, f x = g x) : connected f E ↔ connected g E := by
  have hh : (overlapGraph f).induce (E : Set L) = (overlapGraph g).induce (E : Set L) := by
    ext a b
    change (_ ∧ _) ↔ (_ ∧ _)
    simp only [Function.Embedding.subtype_apply, h a a.property, h b b.property]
  unfold connected
  rw [hh]

private theorem pad_congr {supp : I → Finset G} {E : Finset (I ⊕ Selections.CorrKey G)}
    (h : ∀ a ∈ E.toRight, a.1.Nonempty) :
    ∀ x ∈ E, Sum.elim supp padded x = Sum.elim supp Prod.fst x := by
  intro x hx
  cases x with
  | inl l => rfl
  | inr a => exact ite_eq_left (h a (mem_toRight.mpr hx))

private theorem valid_iff {supp : I → Finset G} {E : Finset (I ⊕ Selections.CorrKey G)}
    (h : ∀ a ∈ E.toRight, a.1.Nonempty ∧ a.2.Nonempty) :
    (connected (Sum.elim supp padded) E ∧ pairwiseDisjoint padded E.toRight ∧
      ∀ l ∈ E.toLeft, ∃ a ∈ E.toRight, ¬ Disjoint (supp l) (padded a)) ↔
    JoinedValid supp E := by
  have hp : ∀ a ∈ E.toRight, padded a = a.1 := fun a ha => ite_eq_left (h a ha).1
  have he := connected_eq (pad_congr (supp := supp) (fun a ha => (h a ha).1))
  have hd := pairwise_eq hp
  constructor
  · intro hv
    refine ⟨he.mp hv.1, hd.mp hv.2.1, ?_, fun a ha => (h a ha).2⟩
    intro l hl
    obtain ⟨a, ha, hla⟩ := hv.2.2 l hl
    exact ⟨a, ha, hp a ha ▸ hla⟩
  · intro hv
    refine ⟨he.mpr hv.1, hd.mpr hv.2.1, ?_⟩
    intro l hl
    obtain ⟨a, ha, hla⟩ := hv.2.2.1 l hl
    exact ⟨a, ha, (hp a ha).symm ▸ hla⟩

private theorem pad_union {supp : I → Finset G} {E : Finset (I ⊕ Selections.CorrKey G)}
    (h : ∀ a ∈ E.toRight, a.1.Nonempty) :
    supportUnion (Sum.elim supp padded) E = (joinKey supp E).1 := by
  unfold joinKey supportUnion
  exact Finset.biUnion_congr rfl (pad_congr h)

omit [AddCommGroup G] in
private theorem marks_iff (supp : I → Finset G)
    (F : Finset (Finset (I ⊕ Selections.CorrKey G))) (e : EdgeOf G) :
    (∃ a ∈ F.biUnion Finset.toRight, e ∈ a.2) ↔
      ∃ k ∈ F.image (joinKey supp), e ∈ k.2 := by
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨E, hE, ha⟩ := mem_biUnion.mp ha
    refine ⟨joinKey supp E, mem_image_of_mem _ hE, ?_⟩
    unfold joinKey
    exact mem_biUnion.mpr ⟨a, ha, he⟩
  · rintro ⟨k, hk, he⟩
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hk
    unfold joinKey at he
    obtain ⟨a, ha, he⟩ := mem_biUnion.mp he
    exact ⟨a, mem_biUnion.mpr ⟨E, hE, ha⟩, he⟩

private def GasFamily (supp : I → Finset G) (A : Finset (EdgeOf G))
    (F : Finset (Finset (I ⊕ Selections.CorrKey G))) : Prop :=
  pairwiseDisjoint (supportUnion (Sum.elim supp padded)) F ∧
    (∀ E ∈ F, connected (Sum.elim supp padded) E ∧ pairwiseDisjoint padded E.toRight ∧
      ∀ l ∈ E.toLeft, ∃ a ∈ E.toRight, ¬ Disjoint (supp l) (padded a)) ∧
    Good A (F.biUnion Finset.toRight)

omit [AddCommGroup G] in
private theorem pairwise_keys {L : Type} {key : L → Selections.CorrKey G} {F : Finset L}
    (hn : ∀ E ∈ F, (key E).1.Nonempty) :
    pairwiseDisjoint (fun E => (key E).1) F ↔
      Set.InjOn key (F : Set L) ∧ pairwiseDisjoint Prod.fst (F.image key) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro E hE E' hE' he
      by_contra hne
      obtain ⟨y, hy⟩ := hn E hE
      have hy' : y ∈ (key E').1 := by rw [← he]; exact hy
      exact disjoint_left.mp (h E hE E' hE' hne) hy hy'
    · intro a ha b hb hne
      obtain ⟨E, hE, rfl⟩ := mem_image.mp ha
      obtain ⟨E', hE', rfl⟩ := mem_image.mp hb
      exact h E hE E' hE' (fun h' => hne (congrArg key h'))
  · rintro ⟨hi, hd⟩ E hE E' hE' hne
    exact hd (key E) (mem_image_of_mem _ hE) (key E') (mem_image_of_mem _ hE')
      (fun he => hne (hi hE hE' he))

private theorem family_test {supp : I → Finset G} {A : Finset (EdgeOf G)}
    {F : Finset (Finset (I ⊕ Selections.CorrKey G))}
    (hv : ∀ E ∈ F, JoinedValid supp E) (hp : ∀ E ∈ F, ∀ a ∈ E.toRight, a.1.Nonempty) :
    GasFamily supp A F ↔
      Set.InjOn (joinKey supp) (F : Set (Finset (I ⊕ Selections.CorrKey G))) ∧
        IsSignedCover A (F.image (joinKey supp)) := by
  have hkeys : ∀ E ∈ F, (joinKey supp E).1.Nonempty ∧ (joinKey supp E).2.Nonempty :=
    fun E hE => valid_key_nonempty (hv E hE) (hp E hE)
  have hpad : ∀ E ∈ F, supportUnion (Sum.elim supp padded) E = (joinKey supp E).1 :=
    fun E hE => pad_union (hp E hE)
  have hpair := (pairwise_eq hpad).trans (pairwise_keys fun E hE => (hkeys E hE).1)
  have hboth : ∀ E ∈ F, ∀ a ∈ E.toRight, a.1.Nonempty ∧ a.2.Nonempty :=
    fun E hE a ha => ⟨hp E hE a ha, (hv E hE).2.2.2 a ha⟩
  constructor
  · intro h
    obtain ⟨hi, hd⟩ := hpair.mp h.1
    refine ⟨hi, hd, ?_, ?_⟩
    · intro a ha
      obtain ⟨E, hE, rfl⟩ := mem_image.mp ha
      exact (hkeys E hE).2
    · intro e
      exact (h.2.2.2 e).trans (marks_iff supp F e)
  · rintro ⟨hi, hd, _, hall⟩
    refine ⟨hpair.mpr ⟨hi, hd⟩, ?_, ?_, ?_⟩
    · intro E hE
      exact (valid_iff (hboth E hE)).mpr (hv E hE)
    · intro a ha
      obtain ⟨E, hE, ha⟩ := mem_biUnion.mp ha
      exact hboth E hE a ha
    · intro e
      exact (hall e).trans (marks_iff supp F e).symm

private theorem gas_family_valid {supp : I → Finset G} {A : Finset (EdgeOf G)}
    {F : Finset (Finset (I ⊕ Selections.CorrKey G))} (h : GasFamily supp A F) :
    (∀ E ∈ F, JoinedValid supp E) ∧ (∀ E ∈ F, ∀ a ∈ E.toRight, a.1.Nonempty) := by
  have hboth : ∀ E ∈ F, ∀ a ∈ E.toRight, a.1.Nonempty ∧ a.2.Nonempty :=
    fun E hE a ha => h.2.2.1 a (mem_biUnion.mpr ⟨E, hE, ha⟩)
  exact ⟨fun E hE => (valid_iff (hboth E hE)).mp (h.2.1 E hE),
    fun E hE a ha => (hboth E hE a ha).1⟩

private noncomputable def rawWeight (K : WeightFamily 𝕜 n G)
    (D : I → Config G n → 𝕜) (V : Config G n) (E : Finset (I ⊕ Selections.CorrKey G)) : 𝕜 :=
  ∏ x ∈ E, Sum.elim (fun l => NormedSpace.exp (D l V) - 1) (fun a => K a.1 a.2 V) x

private noncomputable def joinedWeight (K : WeightFamily 𝕜 n G)
    (supp : I → Finset G) (D : I → Config G n → 𝕜) (V : Config G n)
    (E : Finset (I ⊕ Selections.CorrKey G)) : 𝕜 :=
  if JoinedValid supp E then rawWeight K D V E else 0

omit [AddCommGroup G] in
private theorem joined_weight_ne_zero {K : WeightFamily 𝕜 n G}
    {supp : I → Finset G} {D : I → Config G n → 𝕜} {V : Config G n}
    {E : Finset (I ⊕ Selections.CorrKey G)} (h : joinedWeight K supp D V E ≠ 0) :
    JoinedValid supp E ∧ (∀ a ∈ E.toRight, K a.1 a.2 V ≠ 0) := by
  unfold joinedWeight at h
  split at h
  · rename_i hv
    exact ⟨hv, fun a ha => prod_ne_zero_iff.mp h (.inr a) (mem_toRight.mp ha)⟩
  · exact (h rfl).elim

private theorem family_regroup {K : WeightFamily 𝕜 n G} {T : Periods G}
    {M : ℕ} {u s κ : ℝ} (hK : K.IsRegular T M u s κ) [Fintype G] [Fintype I]
    (supp : I → Finset G) (D : I → Config G n → 𝕜) (V : Config G n)
    (A : Finset (EdgeOf G)) :
    ∑ F ∈ (univ : Finset (Finset (Finset (I ⊕ Selections.CorrKey G)))).filter
      (GasFamily supp A), ∏ E ∈ F, rawWeight K D V E =
    ∑ F ∈ (univ : Finset (Finset (Finset (I ⊕ Selections.CorrKey G)))).filter
      (fun (F : Finset (Finset (I ⊕ Selections.CorrKey G))) =>
        Set.InjOn (joinKey supp) (F : Set (Finset (I ⊕ Selections.CorrKey G))) ∧
        IsSignedCover A (Finset.image (joinKey supp) F)), ∏ E ∈ F, joinedWeight K supp D V E := by
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro F _
  by_cases hG : GasFamily supp A F
  · obtain ⟨hv, hp⟩ := gas_family_valid hG
    rw [ite_eq_left hG, ite_eq_left ((family_test hv hp).mp hG)]
    apply prod_congr rfl
    intro E hE
    simp [joinedWeight, hv E hE]
  · rw [ite_eq_right hG]
    split
    · rename_i hR
      by_contra hn
      have hh := fun E (hE : E ∈ F) =>
        joined_weight_ne_zero (prod_ne_zero_iff.mp (Ne.symm hn) E hE)
      have hv := fun E hE => (hh E hE).1
      have hp := fun E hE a ha => key_nonempty_of_weight hK ((hh E hE).2 a ha)
      exact hG ((family_test hv hp).mpr hR)
    · rfl

omit [AddCommGroup G] in
private theorem summand_eq_key_filter (K : WeightFamily 𝕜 n G)
    (supp : I → Finset G) (D : I → Config G n → 𝕜) (V : Config G n)
    (a : Selections.CorrKey G) (E : Finset (I ⊕ Selections.CorrKey G)) :
    joinCoverSummand K supp D a.1 a.2 E V =
      if joinKey supp E = a then joinedWeight K supp D V E else 0 := by
  by_cases h : joinKey supp E = a
  · have hP := congrArg Prod.fst h
    have hJ := congrArg Prod.snd h
    change supportUnion (Sum.elim supp Prod.fst) E = a.1 at hP
    change E.toRight.biUnion Prod.snd = a.2 at hJ
    simp [joinCoverSummand, h, joinedWeight, JoinedValid, rawWeight, hP, hJ]
  · rw [ite_eq_right h, summand_zero_off_key K supp D a.1 a.2 E V]
    exact h

omit [AddCommGroup G] in
private theorem grouped_weight [Fintype G] [Fintype I] (K : WeightFamily 𝕜 n G)
    (supp : I → Finset G) (D : I → Config G n → 𝕜) (V : Config G n)
    (a : Selections.CorrKey G) :
    ∑ E ∈ univ.filter (fun E => joinKey supp E = a), joinedWeight K supp D V E =
      joinCover K supp D a.1 a.2 V := by
  rw [joinCover, tsum_fintype, sum_filter]
  exact sum_congr rfl (fun E _ => (summand_eq_key_filter K supp D V a E).symm)

/-- The finite exponential identity for a change of the cover. -/
theorem finite_identity {K : WeightFamily 𝕜 n G} {T : Periods G}
    {M : ℕ} {u s κ : ℝ} (hK : K.IsRegular T M u s κ) [Fintype G] [Fintype I]
    (supp : I → Finset G) (D : I → Config G n → 𝕜)
    (hD : ∀ l V, D l V ≠ 0 → ∃ f ∈ T.bondsIn (supp l), u < ‖T.diff V f‖)
    (V : Config G n) :
    NormedSpace.exp (∑ l, D l V) * T.coverSum K u V =
      T.coverSum (joinCover K supp D) u V := by
  classical
  let A := univ.filter fun e => u < ‖T.diff V e‖
  have hgas := Bg.GasResummation.proof supp padded
    (fun l a => ¬ Disjoint (supp l) (padded a)) (Good A)
    (fun l => NormedSpace.exp (D l V) - 1) (fun a => K a.1 a.2 V)
    padded_nonempty (fun _ _ h => h)
  have hregroup := Bg.CoverRegroup.proof (joinKey supp) (joinedWeight K supp D V)
    (IsSignedCover A)
  calc
    _ = _ := initial_cover hK supp D hD V
    _ = ∑ F ∈ (univ : Finset (Finset (Finset (I ⊕ Selections.CorrKey G)))).filter
        (GasFamily supp A), ∏ E ∈ F, rawWeight K D V E := by
      dsimp only at hgas
      unfold GasFamily rawWeight
      convert hgas using 1
      all_goals
        apply sum_congr
        · ext x
          simp only [mem_filter, mem_univ, true_and, Good, A, mem_biUnion]
        · intro x _
          first
          | rfl
          | congr 1
            apply prod_congr
            · ext l
              simp only [mem_filter, mem_univ, true_and]
            · intro l _
              rfl
    _ = _ := family_regroup hK supp D V A
    _ = _ := hregroup
    _ = _ := by
      unfold Periods.coverSum
      apply sum_congr rfl
      intro F _
      exact prod_congr rfl (fun a _ => grouped_weight K supp D V a)

end SigmaModel.CoverChangesProof
