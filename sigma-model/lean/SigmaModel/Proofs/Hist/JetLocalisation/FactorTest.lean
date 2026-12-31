module

public import SigmaModel.Proofs.Hist.JetLocalisation.FactorTerm

/-! Sum the factorisation over choices of exponent derivatives and local groups, P2:L2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryJetInsertion HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {S : Setup d}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {γ : d.Collection} {E : Set d.Word}
  {A D T U : Finset (Fin m)}

private theorem ShortSeparation.mixed_term_zero
    (H : ShortSeparation d C P c₀ cPath α sStar M M₀ β₀ s S.r₀ I v A D γ)
    (Q : Finpartition ((A \ T) ∪ (D \ U)))
    (hq : ¬ ∀ K ∈ Q.parts, K ⊆ A \ T ∨ K ⊆ D \ U) :
    labelledTerm E (shortHistory d M s) S.r₀ I v (shortCollection d E S.r₀ M s I γ) (T ∪ U) Q =
      0 := by
  classical
  push Not at hq
  obtain ⟨K, hK, hn₁, hn₂⟩ := hq
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hn₂
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hn₁
  have ha := Finset.mem_sdiff.mp ((Finset.mem_union.mp (Q.le hK hi)).resolve_right hi')
  have hd := Finset.mem_sdiff.mp ((Finset.mem_union.mp (Q.le hK hj)).resolve_left hj')
  let μ := Measure.pi (fun _ : Q.parts => historyReference (rules := d.rules)
    (budget := d.budget) d.cap)
  unfold labelledTerm
  refine (Eq.trans (b := ∫ _ : Q.parts → d.Word, (0 : ℝ) ∂μ) ?_ (integral_zero _ _))
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  unfold labelledIntegrand
  exact ite_eq_right fun hg => by
    let k : Q.parts := ⟨K, hK⟩
    have hK' := hg.1 k
    have hm₁ : ((g k).sites ∩ Compact.neighbourhood (jetSites d I A) s).Nonempty :=
      ⟨_, Finset.mem_inter.mpr ⟨hK'.2.2.2.2.1 (Finset.mem_image_of_mem _ hi),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, Finset.mem_image_of_mem _ ha.1,
          by simp [siteDist]⟩⟩⟩
    have hm₂ : ((g k).sites ∩ Compact.neighbourhood (jetSites d I D) s).Nonempty :=
      ⟨_, Finset.mem_inter.mpr ⟨hK'.2.2.2.2.1 (Finset.mem_image_of_mem _ hj),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, Finset.mem_image_of_mem _ hd.1,
          by simp [siteDist]⟩⟩⟩
    exact shortHistory_cannot_meet_both H.scale H.separation H.size hK'.1 hK'.2.2.1 hm₁ hm₂

private theorem ShortSeparation.factor_choice
    (H : ShortSeparation d C P c₀ cPath α sStar M M₀ β₀ s S.r₀ I v A D γ)
    (hs : sStar ≤ s) (hE : MeasurableSet E) (hT : T ⊆ A) (hU : U ⊆ D) :
    let η := shortCollection d E S.r₀ M s I γ
    let η₁ := sideCollection d E S.r₀ M s I A γ
    let η₂ := sideCollection d E S.r₀ M s I D γ
    let L := shortHistory d M s
    |(∑ Q : Finpartition ((A ∪ D) \ (T ∪ U)), labelledTerm E L S.r₀ I v η (T ∪ U) Q) -
      (∑ P₁ : Finpartition (A \ T), labelledTerm E L S.r₀ I v η₁ T P₁) *
      (∑ P₂ : Finpartition (D \ U), labelledTerm E L S.r₀ I v η₂ U P₂)| ≤
      partitionCount ^ 2 * factorTermBound C α d.b P M s
        (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card := by
  classical
  let L := shortHistory d M s
  let η := shortCollection d E S.r₀ M s I γ
  let η₁ := sideCollection d E S.r₀ M s I A γ
  let η₂ := sideCollection d E S.r₀ M s I D γ
  let Λ := factorTermBound C α d.b P M s
    (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
  have hΛ : 0 ≤ Λ := factorTermBound_nonneg H.rules.positive.1
    H.rules.positive.2.1 H.scalePos _
  let q (Q : Finpartition ((A \ T) ∪ (D \ U))) := ∀ K ∈ Q.parts, K ⊆ A \ T ∨ K ⊆ D \ U
  let t (Q : Finpartition ((A \ T) ∪ (D \ U))) := labelledTerm E L S.r₀ I v η (T ∪ U) Q
  let h : Disjoint (A \ T) (D \ U) := H.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
  have heq : ∑ Q, t Q = ∑ Q : {Q // q Q}, t Q.1 := by
    have hz : (∑ Q : {Q // ¬ q Q}, t Q.1) = 0 := Finset.sum_eq_zero
      (fun Q _ => H.mixed_term_zero Q.1 Q.2)
    rw [← Fintype.sum_subtype_add_sum_subtype q t, hz, add_zero]
  have hsum := Fintype.sum_equiv (partitionSplit h)
    (fun p => t (mergePartitions h p.1 p.2)) (fun Q : {Q // q Q} => t Q.1) (fun _ => rfl)
  dsimp only
  rw [union_sdiff_union_of_disjoint H.disjoint hT hU]
  change |(∑ Q, t Q) - _| ≤ _
  rw [heq, ← hsum, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hm : m ≤ 9 := by rcases H.admissible.2 with h | h <;> omega
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hP (p : Finpartition (A \ T)) :
      |(∑ q : Finpartition (D \ U), t (mergePartitions h p q)) -
        ∑ q : Finpartition (D \ U), labelledTerm E L S.r₀ I v η₁ T p *
          labelledTerm E L S.r₀ I v η₂ U q| ≤ (partitionCount : ℝ) * Λ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Q _ =>
      H.term_factorisation hs hE hT hU p Q).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_partition_le hm (D \ U)) hΛ
  refine (Finset.sum_le_sum fun p _ => hP p).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_partition_le hm (A \ T))
    (mul_nonneg (Nat.cast_nonneg _) hΛ)

theorem ShortSeparation.test_factorisation
    (H : ShortSeparation d C P c₀ cPath α sStar M M₀ β₀ s S.r₀ I v A D γ)
    (hs : sStar ≤ s) (hE : MeasurableSet E) :
    |shortInsertionTest d E S.r₀ M s I v γ -
      shortInsertionTest d E S.r₀ M s (I ∘ A.orderEmbOfFin rfl) (v ∘ A.orderEmbOfFin rfl) γ *
      shortInsertionTest d E S.r₀ M s (I ∘ D.orderEmbOfFin rfl) (v ∘ D.orderEmbOfFin rfl) γ| ≤
      (2 ^ 18 : ℝ) * partitionCount ^ 2 * factorTermBound C α d.b P M s
        (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card := by
  let Λ := factorTermBound C α d.b P M s
    (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
  have hΛ : 0 ≤ Λ := factorTermBound_nonneg H.rules.positive.1
    H.rules.positive.2.1 H.scalePos _
  have hi := active_shortCollection E M s I H.point.base H.valid
  have hA := active_shortCollection E M s (I ∘ A.orderEmbOfFin rfl) H.point.base H.valid
  have hD := active_shortCollection E M s (I ∘ D.orderEmbOfFin rfl) H.point.base H.valid
  unfold shortInsertionTest
  rw [insertionTest_labelled E _ _ _ _ hi, insertionTest_labelled E _ _ _ _ hA,
    insertionTest_labelled E _ _ _ _ hD, labelledTest_map _ _ _ _ _ _ _ _ H.point.finite,
    labelledTest_map _ _ _ _ _ _ _ _ H.point.finite, HistLog.map_univ_orderEmb,
    HistLog.map_univ_orderEmb]
  let F (B : Finset (Fin m)) := ∑ Q : Finpartition ((A ∪ D) \ B),
    labelledTerm E (shortHistory d M s) S.r₀ I v (shortCollection d E S.r₀ M s I γ) B Q
  let G₁ (T : Finset (Fin m)) := ∑ P₁ : Finpartition (A \ T),
    labelledTerm E (shortHistory d M s) S.r₀ I v (sideCollection d E S.r₀ M s I A γ) T P₁
  let G₂ (U : Finset (Fin m)) := ∑ P₂ : Finpartition (D \ U),
    labelledTerm E (shortHistory d M s) S.r₀ I v (sideCollection d E S.r₀ M s I D γ) U P₂
  have hfull : labelledTest E (shortHistory d M s) S.r₀ I v
      (shortCollection d E S.r₀ M s I γ) Finset.univ =
        ∑ B ∈ (A ∪ D).powerset, F B := by
    unfold F
    rw [H.cover]
    rfl
  rw [hfull]
  change |(∑ B ∈ (A ∪ D).powerset, F B) -
    (∑ T ∈ A.powerset, G₁ T) * (∑ U ∈ D.powerset, G₂ U)| ≤ _
  rw [sum_powerset_disjoint H.disjoint F, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hm : m ≤ 9 := by rcases H.admissible.2 with h | h <;> omega
  have hc (K : Finset (Fin m)) : (K.powerset.card : ℝ) ≤ 2 ^ 9 := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two ((Finset.card_le_univ K).trans (by simpa using hm))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu (T : Finset (Fin m)) (hT : T ∈ A.powerset) :
      |(∑ U ∈ D.powerset, F (T ∪ U)) - ∑ U ∈ D.powerset, G₁ T * G₂ U| ≤
        (2 ^ 9 : ℝ) * ((partitionCount : ℝ) ^ 2 * Λ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun U hU =>
      H.factor_choice hs hE (Finset.mem_powerset.mp hT) (Finset.mem_powerset.mp hU)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc D) (mul_nonneg (sq_nonneg _) hΛ)
  refine (Finset.sum_le_sum fun T hT => hu T hT).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hc A)
    (mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg (sq_nonneg _) hΛ))).trans_eq ?_
  ring

end SigmaModel.HistoryJetLocalisation

