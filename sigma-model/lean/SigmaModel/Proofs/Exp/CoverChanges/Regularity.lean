module

public import SigmaModel.Proofs.Exp.CoverChanges.Absolute

/-!
# Grouping the absolute bounds for changes of cover (L1743–L1750)

The support of a component contains the union of the assigned bonds. The series at a
fixed support has a countably supported majorant, even for an uncountable site type.
-/

public section

namespace SigmaModel.CoverChangesProof

open Bg.Polymer Finset
open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G I : Type} [AddCommGroup G]

/-- The two indices of a joined cover coefficient. -/
@[expose] noncomputable def joinKey (supp : I → Finset G)
    (E : Finset (I ⊕ Selections.CorrKey G)) : Selections.CorrKey G :=
  (supportUnion (Sum.elim supp Prod.fst) E, E.toRight.biUnion Prod.snd)

omit [AddCommGroup G] in
private theorem subset_union {L : Type} {f : L → Finset G} {E : Finset L} {x : L}
    (hx : x ∈ E) : f x ⊆ supportUnion f E :=
  fun _ hy => mem_biUnion.mpr ⟨x, hx, hy⟩

private theorem connected_union {L : Type} (T : Periods G) (f : L → Finset G) (E : Finset L)
    (hc : connected f E) (hn : ∀ l ∈ E, (f l).Nonempty)
    (hf : ∀ l ∈ E, T.Connected (f l)) : T.Connected (supportUnion f E) := by
  let P := supportUnion f E
  let R := fun a b => b ∈ P ∧ T.Adj a b
  choose c hmem using fun l : (E : Set L) => hn l l.property
  have hpath (l : (E : Set L)) {x y : G} (hx : x ∈ f l) (hy : y ∈ f l) :
      Relation.ReflTransGen R x y :=
    Relation.ReflTransGen.mono (p := R)
      (fun _ _ h => ⟨subset_union l.property h.1, h.2⟩) x y (hf l l.property x hx y hy)
  let Gr := (overlapGraph f).induce (E : Set L)
  have hedge {a b : (E : Set L)} (h : Gr.Adj a b) :
      Relation.ReflTransGen R (c a) (c b) := by
    have hh : (overlapGraph f).Adj a b := h
    rw [overlapGraph, SimpleGraph.fromRel_adj] at hh
    obtain ⟨z, ha, hb⟩ : ∃ z ∈ f a, z ∈ f b := by
      rcases hh.2 with h | h
      · exact not_disjoint_iff.mp h
      · obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp h
        exact ⟨z, hz', hz⟩
    exact (hpath a (hmem a) ha).trans (hpath b hb (hmem b))
  have hcc' {a b : (E : Set L)} (hab : Relation.ReflTransGen Gr.Adj a b) :
      Relation.ReflTransGen R (c a) (c b) := by
    induction hab with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (hedge h)
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
  obtain ⟨b, hb, hyb⟩ := mem_biUnion.mp hy
  let aa : (E : Set L) := ⟨a, ha⟩
  let bb : (E : Set L) := ⟨b, hb⟩
  have hab := (SimpleGraph.reachable_iff_reflTransGen aa bb).mp (hc.preconnected aa bb)
  have hcc := hcc' hab
  exact (hpath aa hxa (hmem aa)).trans (hcc.trans (hpath bb (hmem bb) hyb))

omit [AddCommGroup G] in
/-- A summand vanishes away from its own key. -/
theorem summand_zero_off_key (K : WeightFamily 𝕜 n G) (supp : I → Finset G)
    (D : I → Config G n → 𝕜) (P : Finset G) (J : Finset (EdgeOf G))
    (E : Finset (I ⊕ Selections.CorrKey G)) (V : Config G n)
    (h : joinKey supp E ≠ (P, J)) :
    joinCoverSummand K supp D P J E V = 0 := by
  unfold joinCoverSummand
  split
  · rename_i hh
    exact (h (Prod.ext hh.2.2.2.2.1 hh.2.2.2.2.2)).elim
  · rfl

omit [AddCommGroup G] in
private theorem measurable_summand (K : WeightFamily 𝕜 n G)
    (supp : I → Finset G) (D : I → Config G n → 𝕜)
    (hK : ∀ P J, Measurable (K P J)) (hD : ∀ l, Measurable (D l))
    (P : Finset G) (J : Finset (EdgeOf G)) (E : Finset (I ⊕ Selections.CorrKey G)) :
    Measurable (joinCoverSummand K supp D P J E) := by
  unfold joinCoverSummand
  split
  · apply Finset.measurable_fun_prod
    intro x _
    cases x with
    | inl l => exact (NormedSpace.exp_continuous.measurable.comp (hD l)).sub measurable_const
    | inr a => exact hK a.1 a.2
  · exact measurable_const

omit [AddCommGroup G] in
private theorem local_summand (K : WeightFamily 𝕜 n G)
    (supp : I → Finset G) (D : I → Config G n → 𝕜)
    (hK : ∀ P J, DependsOn (K P J) (P : Set G))
    (hD : ∀ l, DependsOn (D l) (supp l : Set G))
    (P : Finset G) (J : Finset (EdgeOf G)) (E : Finset (I ⊕ Selections.CorrKey G)) :
    DependsOn (joinCoverSummand K supp D P J E) (P : Set G) := by
  intro V W hVW
  unfold joinCoverSummand
  split
  · rename_i h
    apply prod_congr rfl
    intro x hx
    have hh : Sum.elim supp Prod.fst x ⊆ P := h.2.2.2.2.1 ▸ subset_union hx
    cases x with
    | inl l =>
      exact congrArg (fun z => NormedSpace.exp z - 1) (hD l (fun y hy => hVW y (hh hy)))
    | inr a => exact hK a.1 a.2 (fun y hy => hVW y (hh hy))
  · rfl

omit [AddCommGroup G] in
private theorem invariant_summand (K : WeightFamily 𝕜 n G)
    (supp : I → Finset G) (D : I → Config G n → 𝕜)
    (hK : ∀ P J (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, K P J (rotConfig g V) = K P J V)
    (hD : ∀ l (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, D l (rotConfig g V) = D l V)
    (P : Finset G) (J : Finset (EdgeOf G)) (E : Finset (I ⊕ Selections.CorrKey G))
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config G n) :
    joinCoverSummand K supp D P J E (rotConfig g V) = joinCoverSummand K supp D P J E V := by
  unfold joinCoverSummand
  split
  · apply prod_congr rfl
    intro x _
    cases x with
    | inl l => exact congrArg (fun z => NormedSpace.exp z - 1) (hD l g V)
    | inr a => exact hK a.1 a.2 g V
  · rfl

private theorem active_summand {K : WeightFamily 𝕜 n G}
    {supp : I → Finset G} {D : I → Config G n → 𝕜}
    {T : Periods G} {M : ℕ} {u s κ : ℝ} (hK : K.IsRegular T M u s κ)
    (hsupp : ∀ l, (supp l).Nonempty) (hc : ∀ l, T.Connected (supp l))
    {P : Finset G} {J : Finset (EdgeOf G)} {E : Finset (I ⊕ Selections.CorrKey G)}
    {V : Config G n} (hz : joinCoverSummand K supp D P J E V ≠ 0) :
    J.Nonempty ∧ T.sites J ⊆ P ∧ T.Connected P ∧ ∀ e ∈ J, u < ‖T.diff V e‖ := by
  unfold joinCoverSummand at hz
  split at hz
  · rename_i h
    have hprod := prod_ne_zero_iff.mp hz
    have ha (a : Selections.CorrKey G) (ha : a ∈ E.toRight) :=
      hK.active a.1 a.2 V (hprod (.inr a) (mem_toRight.mp ha))
    have hright : E.toRight.Nonempty := by
      obtain ⟨⟨x, hx⟩⟩ := h.1.nonempty
      cases x with
      | inl l =>
        obtain ⟨a, ha, _⟩ := h.2.2.1 l (mem_toLeft.mpr hx)
        exact ⟨a, ha⟩
      | inr a => exact ⟨a, mem_toRight.mpr hx⟩
    have hJ : J = E.toRight.biUnion Prod.snd := h.2.2.2.2.2.symm
    have hP : P = supportUnion (Sum.elim supp Prod.fst) E := h.2.2.2.2.1.symm
    refine ⟨hJ ▸ hright.biUnion (fun a ha' => (ha a ha').1), ?_, ?_, ?_⟩
    · intro y hy
      rw [hJ, Periods.sites] at hy
      have hy' : ∃ e ∈ E.toRight.biUnion Prod.snd, y = e.1 ∨ y = T.tip e := by
        rcases mem_union.mp hy with hy | hy
        · obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          exact ⟨e, he, Or.inl rfl⟩
        · obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          exact ⟨e, he, Or.inr rfl⟩
      obtain ⟨e, he, hye⟩ := hy'
      obtain ⟨a, ha', hea⟩ := mem_biUnion.mp he
      have hy'' : y ∈ T.sites a.2 := by
        rcases hye with rfl | rfl
        · exact mem_union_left _ (mem_image_of_mem _ hea)
        · exact mem_union_right _ (mem_image_of_mem _ hea)
      rw [hP]
      exact subset_union (f := Sum.elim supp Prod.fst) (mem_toRight.mp ha')
        ((ha a ha').2.1 hy'')
    · rw [hP]
      apply connected_union T _ E h.1
      · intro x hx
        cases x with
        | inl l => exact hsupp l
        | inr a =>
          obtain ⟨e, he⟩ := (ha a (mem_toRight.mpr hx)).1
          exact ⟨e.1, (ha a (mem_toRight.mpr hx)).2.1
            (mem_union_left _ (mem_image_of_mem _ he))⟩
      · intro x hx
        cases x with
        | inl l => exact hc l
        | inr a => exact (ha a (mem_toRight.mpr hx)).2.2.1
    · intro e he
      rw [hJ] at he
      obtain ⟨a, ha', he⟩ := mem_biUnion.mp he
      exact (ha a ha').2.2.2 e he
  · exact (hz rfl).elim

private noncomputable def keyMajorant (supp : I → Finset G)
    (N : Finset (I ⊕ Selections.CorrKey G) → ℝ) (a : Selections.CorrKey G)
    (E : Finset (I ⊕ Selections.CorrKey G)) : ℝ :=
  if a.1.Nonempty ∧ joinKey supp E = a then N E else 0

private noncomputable def rowMajorant (supp : I → Finset G)
    (N : Finset (I ⊕ Selections.CorrKey G) → ℝ) (T : Periods G) (M : ℕ) (s : ℝ)
    (y : G) (E : Finset (I ⊕ Selections.CorrKey G)) : ℝ :=
  if y ∈ (joinKey supp E).1 then Real.exp (s * T.load M (joinKey supp E).1) * N E else 0

omit [AddCommGroup G] in
private theorem key_nonneg {supp : I → Finset G}
    {N : Finset (I ⊕ Selections.CorrKey G) → ℝ} (hn : ∀ E, 0 ≤ N E)
    (a : Selections.CorrKey G) (E : Finset (I ⊕ Selections.CorrKey G)) :
    0 ≤ keyMajorant supp N a E := by
  unfold keyMajorant
  split <;> simp_all

private theorem row_nonneg {supp : I → Finset G}
    {N : Finset (I ⊕ Selections.CorrKey G) → ℝ} (hn : ∀ E, 0 ≤ N E)
    (T : Periods G) (M : ℕ) (s : ℝ) (y : G) (E : Finset (I ⊕ Selections.CorrKey G)) :
    0 ≤ rowMajorant supp N T M s y E := by
  unfold rowMajorant
  split
  · exact mul_nonneg (Real.exp_pos _).le (hn E)
  · exact le_rfl

private theorem row_bound {supp : I → Finset G} {N : Finset (I ⊕ Selections.CorrKey G) → ℝ}
    {T : Periods G} {M : ℕ} {s B : ℝ} (hn : ∀ E, 0 ≤ N E)
    (hsite : SiteLe T M s (supportUnion (Sum.elim supp Prod.fst))
      (fun E => 2 ^ E.card * N E) B) (y : G) :
    Summable (rowMajorant supp N T M s y) ∧ (∑' E, rowMajorant supp N T M s y E) ≤ B := by
  have hsum (Y : Finset (Finset (I ⊕ Selections.CorrKey G))) :
      ∑ E ∈ Y, rowMajorant supp N T M s y E ≤ B := by
    unfold rowMajorant
    rw [← sum_filter]
    refine le_trans (sum_le_sum fun E hE => ?_) (hsite y _ fun E hE => (mem_filter.mp hE).2)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have h : (1 : ℝ) ≤ 2 ^ E.card := one_le_pow₀ (by norm_num)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (hn E)
  exact ⟨summable_of_sum_le (row_nonneg hn T M s y) hsum,
    Real.tsum_le_of_sum_le (row_nonneg hn T M s y) hsum⟩

private theorem key_weight_le_row {supp : I → Finset G}
    {N : Finset (I ⊕ Selections.CorrKey G) → ℝ} (hn : ∀ E, 0 ≤ N E)
    (T : Periods G) (M : ℕ) (s : ℝ) (y : G) (a : Selections.CorrKey G)
    (hy : y ∈ a.1) (E : Finset (I ⊕ Selections.CorrKey G)) :
    Real.exp (s * T.load M a.1) * keyMajorant supp N a E ≤ rowMajorant supp N T M s y E := by
  unfold keyMajorant
  split
  · rename_i h
    rw [rowMajorant, h.2, ite_eq_left hy]
  · rw [mul_zero]
    exact row_nonneg hn T M s y E

private theorem key_summable {supp : I → Finset G}
    {N : Finset (I ⊕ Selections.CorrKey G) → ℝ}
    {T : Periods G} {M : ℕ} {s B : ℝ} (hs : 0 ≤ s) (hn : ∀ E, 0 ≤ N E)
    (hsite : SiteLe T M s (supportUnion (Sum.elim supp Prod.fst))
      (fun E => 2 ^ E.card * N E) B) (a : Selections.CorrKey G) :
    Summable (keyMajorant supp N a) := by
  by_cases h : a.1.Nonempty
  · obtain ⟨y, hy⟩ := h
    apply (row_bound hn hsite y).1.of_nonneg_of_le (key_nonneg hn a)
    intro E
    have hh : 1 ≤ Real.exp (s * T.load M a.1) := Real.one_le_exp (by positivity)
    calc
      keyMajorant supp N a E ≤ Real.exp (s * T.load M a.1) * keyMajorant supp N a E := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (key_nonneg hn a E)
      _ ≤ _ := key_weight_le_row hn T M s y a hy E
  · have h' : keyMajorant supp N a = fun _ => 0 := by
      funext E
      simp [keyMajorant, h]
    rw [h']
    exact summable_zero

private theorem grouped_site_bound {supp : I → Finset G}
    {N : Finset (I ⊕ Selections.CorrKey G) → ℝ} {T : Periods G} {M : ℕ} {s B : ℝ}
    (hs : 0 ≤ s) (hn : ∀ E, 0 ≤ N E)
    (hsite : SiteLe T M s (supportUnion (Sum.elim supp Prod.fst))
      (fun E => 2 ^ E.card * N E) B) :
    SiteLe T M s Prod.fst (fun a => ∑' E, keyMajorant supp N a E) B := by
  intro y Y hY
  let w := fun (a : Selections.CorrKey G) E =>
    Real.exp (s * T.load M a.1) * keyMajorant supp N a E
  have hw (a : Selections.CorrKey G) : Summable (w a) :=
    (key_summable hs hn hsite a).mul_left _
  have hrow (E : Finset (I ⊕ Selections.CorrKey G)) :
      ∑ a ∈ Y, w a E ≤ rowMajorant supp N T M s y E := by
    by_cases h : joinKey supp E ∈ Y
    · rw [sum_eq_single (joinKey supp E)]
      · exact key_weight_le_row hn T M s y _ (hY _ h) E
      · intro a ha hne
        simp [w, keyMajorant, Ne.symm hne]
      · exact fun hn => (hn h).elim
    · rw [sum_eq_zero (fun a ha => show w a E = 0 from by
        have hne : joinKey supp E ≠ a := fun he => h (he.symm ▸ ha)
        simp [w, keyMajorant, hne])]
      exact row_nonneg hn T M s y E
  have hnonneg (E : Finset (I ⊕ Selections.CorrKey G)) : 0 ≤ ∑ a ∈ Y, w a E :=
    sum_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (key_nonneg hn a E)
  have hrowSum := (row_bound hn hsite y).1
  have hsum := hrowSum.of_nonneg_of_le hnonneg hrow
  calc
    _ = ∑ a ∈ Y, ∑' E, w a E := by
      apply sum_congr rfl
      intro a _
      exact tsum_mul_left.symm
    _ = ∑' E, ∑ a ∈ Y, w a E := (Summable.tsum_finsetSum (fun a _ => hw a)).symm
    _ ≤ ∑' E, rowMajorant supp N T M s y E := hsum.tsum_le_tsum hrow hrowSum
    _ ≤ B := (row_bound hn hsite y).2

/-- Summing the majorant at a fixed key preserves every regularity condition. -/
theorem regular_of_absolute {K : WeightFamily 𝕜 n G}
    {supp : I → Finset G} {D : I → Config G n → 𝕜}
    {T : Periods G} {M : ℕ} {u s s₁ κ B : ℝ} (hs : 0 ≤ s)
    (hK : K.IsRegular T M u s₁ κ) (hsupp : ∀ l, (supp l).Nonempty)
    (hc : ∀ l, T.Connected (supp l)) (hm : ∀ l, Measurable (D l))
    (hl : ∀ l, DependsOn (D l) (supp l : Set G))
    (hi : ∀ l (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, D l (rotConfig g V) = D l V)
    (N : Finset (I ⊕ Selections.CorrKey G) → ℝ) (hn : ∀ E, 0 ≤ N E)
    (hb : ∀ P J E V, ‖joinCoverSummand K supp D P J E V‖ ≤ N E)
    (hsite : SiteLe T M s (supportUnion (Sum.elim supp Prod.fst))
      (fun E => 2 ^ E.card * N E) B)
    (habs : ∀ P J V, Summable fun E => ‖joinCoverSummand K supp D P J E V‖) :
    (joinCover K supp D).IsRegular T M u s B := by
  have hkey (P : Finset G) (J : Finset (EdgeOf G))
      (E : Finset (I ⊕ Selections.CorrKey G)) (V : Config G n) :
      ‖joinCoverSummand K supp D P J E V‖ ≤ keyMajorant supp N (P, J) E := by
    unfold keyMajorant
    split
    · exact hb P J E V
    · rename_i h
      have hz : joinCoverSummand K supp D P J E V = 0 := by
        by_contra hne
        have ha := active_summand hK hsupp hc hne
        obtain ⟨e, he⟩ := ha.1
        have hP : P.Nonempty := ⟨e.1, ha.2.1 (mem_union_left _ (mem_image_of_mem _ he))⟩
        have hk : joinKey supp E = (P, J) := by
          by_contra hne'
          exact hne (summand_zero_off_key K supp D P J E V hne')
        exact h ⟨hP, hk⟩
      simp [hz]
  refine ⟨hK.scale_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro P J
    let W := Function.support (keyMajorant supp N (P, J))
    have hsum := key_summable hs hn hsite (P, J)
    let : Countable W := hsum.countable_support.to_subtype
    have hmeas : Measurable (fun V => ∑' E : W, joinCoverSummand K supp D P J E V) :=
      Measurable.tsum fun E => measurable_summand K supp D hK.measurable hm P J E
    have he : (fun V => ∑' E : W, joinCoverSummand K supp D P J E V) = joinCover K supp D P J := by
      funext V
      unfold joinCover
      apply tsum_subtype_eq_of_support_subset
        (f := fun E => joinCoverSummand K supp D P J E V) (s := W)
      intro E hE
      apply Function.mem_support.mpr
      intro hz
      exact (Function.mem_support.mp hE)
        (norm_eq_zero.mp (le_antisymm ((hkey P J E V).trans_eq hz) (norm_nonneg _)))
    exact he ▸ hmeas
  · intro P J V W hVW
    exact tsum_congr (fun E => local_summand K supp D hK.isLocal hl P J E hVW)
  · intro P J V hne
    have hex : ∃ E, joinCoverSummand K supp D P J E V ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (by simp [joinCover, h])
    obtain ⟨E, hE⟩ := hex
    exact active_summand hK hsupp hc hE
  · intro P J g V
    exact tsum_congr (fun E => invariant_summand K supp D hK.invariant hi P J E g V)
  · refine ⟨fun P J => ∑' E, keyMajorant supp N (P, J) E, ?_,
      grouped_site_bound hs hn hsite⟩
    intro P J V
    exact (norm_tsum_le_tsum_norm (habs P J V)).trans
      ((habs P J V).tsum_le_tsum (hkey P J · V) (key_summable hs hn hsite (P, J)))

end SigmaModel.CoverChangesProof
