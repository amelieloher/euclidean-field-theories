module

public import SigmaModel.Proofs.Hist.Insertion.Energy
public import SigmaModel.Proofs.Hist.Insertion.Collections

/-!
# `HistoryInsertionSmallness`: jets of the exponent (P2:L2233–2238)

The jets of the exponent at any collection with supported members, and their smallness when no
member meets the neighbourhood of radius `⌈b⌉` of the differentiated blocks. Also the two
bounds for the sums over partitions of the labels on the exponential.
-/

public section

open Filter Set SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- A bound for the number of partitions of the derivative labels. -/
@[expose] def partitionCount : ℕ := ∑ m ∈ Finset.range 10, Fintype.card (Finset (Finset (Fin m)))

theorem card_partition_le (hm : m ≤ 9) (s : Finset (Fin m)) :
    Fintype.card (Finpartition s) ≤ partitionCount := by
  have h : Fintype.card (Finpartition s) ≤ Fintype.card (Finset (Finset (Fin m))) :=
    Fintype.card_le_of_injective (fun P : Finpartition s => P.parts)
      fun P Q h => Finpartition.ext h
  exact h.trans (Finset.single_le_sum
    (f := fun m => Fintype.card (Finset (Finset (Fin m)))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega)))

/-- The differentiated blocks. -/
@[expose] def jetBlocks (d : StepData X Y (Site R R) J n) (I : Fin m → X ⊕ Y) :
    Finset (Site R R) :=
  Finset.univ.image (d.blockOf ∘ I)

/-- The total load of a collection on the differentiated blocks. -/
@[expose] def jetLoad (I : Fin m → X ⊕ Y) (η : d.Collection) : ℕ :=
  ∑ x ∈ jetBlocks d I, load η x

/-- The differentiated blocks and their neighbourhoods of radius `⌈b⌉`. -/
@[expose] noncomputable def nearSites (d : StepData X Y (Site R R) J n) (I : Fin m → X ⊕ Y) :
    Finset (Site R R) :=
  jetBlocks d I ∪ (jetBlocks d I).biUnion fun x => Compact.ball x ⌈d.b⌉₊

/-- Some member meets the neighbourhood. -/
@[expose] def Meets (I : Fin m → X ⊕ Y) (γ : d.Collection) : Prop :=
  ∃ y ∈ nearSites d I, ∃ g ∈ memberList γ, y ∈ g.sites

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem card_jetBlocks_le (I : Fin m → X ⊕ Y) : (jetBlocks d I).card ≤ m :=
  Finset.card_image_le.trans (by simp)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem subset_admissible {I : Fin m → X ⊕ Y} (hI : admissibleJet I)
    {K : Finset (Fin m)} (hK : K.Nonempty) : admissibleJet (I ∘ K.orderEmbOfFin rfl) := by
  have h1 : 1 ≤ K.card := hK.card_pos
  have h2 : K.card ≤ m := (Finset.card_le_univ K).trans_eq (by simp)
  refine ⟨h1, ?_⟩
  rcases hI.2 with h | h
  · exact Or.inl (h2.trans h)
  by_cases h8 : K.card ≤ 8
  · exact Or.inl h8
  have h9 : K.card ≤ 9 := by omega
  exact Or.inr ⟨by omega, fun i => h.2 _⟩

private theorem exponent_jet {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) {r : State X Y n}
    (hr : r ∈ d.chart) (η : d.Collection) (hu : Collection.undo η r ∈ d.chart) {k : ℕ}
    (I : Fin k → X ⊕ Y) (v : Fin k → Amb n) :
    jointJet (fun r' => d.exponent r' η) r I v =
      -d.b * (jointJet (fun r' => d.energy (undoList d (moves d η) r')) r I v -
        jointJet d.energy r I v) := by
  rw [undo_eq] at hu
  have h1 := undone_smoothAt hd hs (moves d η) (r := r) hu
  have h2 := undone_smoothAt hd hs [] (r := r) (show undoList d [] r ∈ d.chart from hr)
  set x : X ⊕ Y → Amb n := fun w => (joinState r w : Amb n) with hx
  set F := normalizedExtension
    ((fun r' => d.energy (undoList d (moves d η) r')) ∘ splitState) with hF
  set G := normalizedExtension (d.energy ∘ splitState) with hG
  have hG' : ContDiffAt ℝ (⊤ : ℕ∞) G x := h2
  have h : normalizedExtension ((fun r' => d.exponent r' η) ∘ splitState) =
      (-d.b) • fun y => F y - G y := by
    funext y
    rw [Pi.smul_apply, hF, hG]
    unfold normalizedExtension
    split_ifs
    · change -d.b * (d.energy (Collection.undo η _) - d.energy _) = _
      rw [undo_eq]
      rfl
    · simp
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  change iteratedFDeriv ℝ k (normalizedExtension ((fun r' => d.exponent r' η) ∘ splitState))
      x (fun j => Pi.single (I j) (v j)) =
    -d.b * (iteratedFDeriv ℝ k F x (fun j => Pi.single (I j) (v j)) -
      iteratedFDeriv ℝ k G x (fun j => Pi.single (I j) (v j)))
  rw [h, iteratedFDeriv_const_smul_apply ((h1.of_le hk).sub (hG'.of_le hk)),
    show (fun y => F y - G y) = F - G from rfl,
    iteratedFDeriv_sub_apply (h1.of_le hk) (hG'.of_le hk)]
  simp only [smul_apply, sub_apply, smul_eq_mul]

private theorem energy_le {C : ℝ} {P : ℕ} {c₀ cPath α : ℝ} {sStar : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hi : Incoming d C P α sStar) (hα : 0 ≤ α)
    {r : State X Y n} (hr : r ∈ d.chart) {k : ℕ} (I : Fin k → X ⊕ Y) (v : Fin k → Amb n)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |jointJet d.energy r I v| ≤ C * d.b ^ P := by
  have hC : 0 ≤ C := zero_le_one.trans hd.positive.1
  have hb : 0 ≤ d.b := zero_le_one.trans hd.positive.2.1
  refine (hi.bounds r hr k I v hI hv).trans
    (mul_le_of_le_one_right (mul_nonneg hC (pow_nonneg hb _)) ?_)
  rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
  positivity

/-- The jets of the exponent at any collection with supported members. -/
theorem phi_le {C : ℝ} {P : ℕ} {c₀ cPath α : ℝ} {sStar : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hi : Incoming d C P α sStar) (hα : 0 ≤ α) {r : State X Y n} (hr : r ∈ d.chart)
    (η : d.Collection) (hη : Collection.Valid d.cap η) (hu : Collection.undo η r ∈ d.chart)
    {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    {K : Finset (Fin m)} (hK : K.Nonempty) :
    |subsetJet (fun r' => d.exponent r' η) r I v K| ≤
      (chainConst C + C + 1) * d.b ^ (P + 1) * growth C ^ (9 * jetLoad I η) := by
  have hC : 1 ≤ C := hd.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hb : 0 ≤ d.b := zero_le_one.trans hd.positive.2.1
  have hΛ := one_le_growth hC
  have hK0 := chainConst_nonneg hC0
  have hsub := subset_admissible hI hK
  have hvalid : ∀ g ∈ memberList η, g.Valid := by
    intro g hg
    obtain ⟨j, hj⟩ := mem_memberList.1 hg
    exact (hη.1 j g hj).1.1
  have hN : ∀ i, ((moves d η).filter (keep d (d.blockOf
      ((I ∘ K.orderEmbOfFin rfl) i)))).length ≤ jetLoad I η := by
    intro i
    refine (filter_length_le hvalid _).trans (Finset.single_le_sum
      (f := fun x => load η x) (fun _ _ => Nat.zero_le _) ?_)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h1 := undone_jet_le hd hs hi hα (moves d η) (r := r) (by rwa [undo_eq] at hu)
    (I ∘ K.orderEmbOfFin rfl) (v ∘ K.orderEmbOfFin rfl) hsub (fun _ => hv _) hN
  have h2 := energy_le hd hi hα hr (I ∘ K.orderEmbOfFin rfl) (v ∘ K.orderEmbOfFin rfl)
    hsub (fun _ => hv _)
  have h3 : (1 : ℝ) ≤ growth C ^ (9 * jetLoad I η) := one_le_pow₀ hΛ
  rw [subsetJet, exponent_jet hd hs hr η hu, abs_mul, abs_neg, abs_of_nonneg hb]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) hb).trans ?_
  have h4 : C * d.b ^ P ≤ (C + 1) * d.b ^ P * growth C ^ (9 * jetLoad I η) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (pow_nonneg hb _))
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (pow_nonneg hb _)) h3)
  calc d.b * (chainConst C * d.b ^ P * growth C ^ (9 * jetLoad I η) + C * d.b ^ P)
      ≤ d.b * (chainConst C * d.b ^ P * growth C ^ (9 * jetLoad I η) +
          (C + 1) * d.b ^ P * growth C ^ (9 * jetLoad I η)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h4) hb
    _ = _ := by ring

/-- The jets of the exponent when no member meets the neighbourhood. -/
theorem phi_small {C : ℝ} {P : ℕ} {c₀ cPath α : ℝ} {sStar : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hi : Incoming d C P α sStar) (hα : 0 ≤ α) {r : State X Y n} (hr : r ∈ d.chart)
    (γ : d.Collection) (hγ : Collection.Valid d.cap γ) (hu : Collection.undo γ r ∈ d.chart)
    {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hfar : ¬ Meets I γ) {K : Finset (Fin m)} (hK : K.Nonempty) :
    |subsetJet (fun r' => d.exponent r' γ) r I v K| ≤
      (chainConst C + C + 1) * d.b ^ (P + 1) * Real.exp (-α * d.b) := by
  have hC : 1 ≤ C := hd.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hb : 0 ≤ d.b := zero_le_one.trans hd.positive.2.1
  have hK0 := chainConst_nonneg hC0
  have hsub := subset_admissible hI hK
  have hnil : ∀ o ∈ nearSites d I, (moves d γ).filter (keep d o) = [] := by
    intro o ho
    have hvalid : ∀ g ∈ memberList γ, g.Valid := by
      intro g hg
      obtain ⟨j, hj⟩ := mem_memberList.1 hg
      exact (hγ.1 j g hj).1.1
    have h0 : load γ o = 0 := by
      by_contra h0
      obtain ⟨j, g, hj, hog, -⟩ := load_slot hd.locality hγ o h0
      exact hfar ⟨o, ho, g, mem_memberList.2 ⟨j, hj⟩,
        moving_subset_sites hd.locality g (hγ.1 j g hj).1 hog⟩
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (h0 ▸ filter_length_le hvalid o))
  have hagree : ∀ A ⊆ nearSites d I, d.Agree A r (undoList d (moves d γ) r) := by
    intro A hA z hz
    have h := undoList_filter hd.blockMap hd.locality (d.blockOf z) (moves d γ)
      (r := r) (r' := r) (fun _ _ => rfl) z rfl
    rw [hnil _ (hA hz)] at h
    exact h.symm
  have hmem : ∀ i, d.blockOf (I i) ∈ jetBlocks d I := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hu' : undoList d (moves d γ) r ∈ d.chart := by rwa [undo_eq] at hu
  have h0 : ∀ i, (moves d γ).filter (keep d (d.blockOf
      ((I ∘ K.orderEmbOfFin rfl) i))) = [] := fun i =>
    hnil _ (Finset.mem_union_left _ (hmem _))
  have hpos : 0 < K.card := hK.card_pos
  have hag := hi.jetAgreement r hr _ hu' K.card (I ∘ K.orderEmbOfFin rfl)
    (v ∘ K.orderEmbOfFin rfl) hsub (fun _ => hv _) ⟨0, hpos⟩ ⌈d.b⌉₊
    (hagree _ fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_union_left _ (hmem _))
    (hagree _ fun x hx => Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨_, hmem _, hx⟩))
  have he : Real.exp (-α * (⌈d.b⌉₊ : ℝ)) ≤ Real.exp (-α * d.b) := by
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hα
  rw [subsetJet, exponent_jet hd hs hr γ hu, abs_mul, abs_neg, abs_of_nonneg hb,
    undone_jet_eq hd hs (moves d γ) hu' _ _ h0, abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (hag.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg hC0 (pow_nonneg hb _)))) hb).trans ?_
  have h4 : d.b * (C * d.b ^ P * Real.exp (-α * d.b)) =
      C * d.b ^ (P + 1) * Real.exp (-α * d.b) := by ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith : C ≤ chainConst C + C + 1) (pow_nonneg hb _)) (Real.exp_pos _).le

theorem partition_sum_le (hm : m ≤ 9) (A : Finset (Fin m)) (j : Finset (Fin m) → ℝ)
    {β : ℝ} (hβ : 1 ≤ β) (h : ∀ K : Finset (Fin m), K.Nonempty → |j K| ≤ β) :
    |∑ Q : Finpartition A, ∏ K ∈ Q.parts, j K| ≤ partitionCount * β ^ 9 := by
  have hterm : ∀ Q : Finpartition A, |∏ K ∈ Q.parts, j K| ≤ β ^ 9 := by
    intro Q
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun K hK => h K (Q.nonempty_of_mem_parts hK)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hβ (Q.card_parts_le_card.trans
      ((Finset.card_le_univ A).trans (by simpa using hm)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Q _ => hterm Q).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_partition_le hm A)
    (pow_nonneg (zero_le_one.trans hβ) _)

theorem partition_sum_small (hm : m ≤ 9) {A : Finset (Fin m)} (hA : A.Nonempty)
    (j : Finset (Fin m) → ℝ) {β ε : ℝ} (hβ : 1 ≤ β) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : ∀ K : Finset (Fin m), K.Nonempty → |j K| ≤ β * ε) :
    |∑ Q : Finpartition A, ∏ K ∈ Q.parts, j K| ≤ partitionCount * (β ^ 9 * ε) := by
  have hterm : ∀ Q : Finpartition A, |∏ K ∈ Q.parts, j K| ≤ β ^ 9 * ε := by
    intro Q
    have hne : Q.parts.Nonempty := by
      refine Q.parts_nonempty ?_
      simpa using hA.ne_empty
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun K hK => h K (Q.nonempty_of_mem_parts hK)).trans ?_
    rw [Finset.prod_const, mul_pow]
    refine mul_le_mul (pow_le_pow_right₀ hβ (Q.card_parts_le_card.trans
      ((Finset.card_le_univ A).trans (by simpa using hm)))) ?_ (pow_nonneg hε _)
      (pow_nonneg (zero_le_one.trans hβ) _)
    exact pow_le_of_le_one hε hε1 hne.card_pos.ne'
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Q _ => hterm Q).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_partition_le hm A)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hβ) _) hε)

end SigmaModel.HistoryInsertionSmallness
