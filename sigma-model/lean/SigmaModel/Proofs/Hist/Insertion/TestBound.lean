module

public import SigmaModel.Proofs.Hist.Insertion.Jets
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# `HistoryInsertionSmallness`: the pointwise bound of the test (P2:L2224–2238)

The inserted terms keep the drop of the inserted histories, which absorbs the jets of their
weights and the growth of the energy jets. The term without insertions is small unless a member
meets the neighbourhood of radius `⌈b⌉` of the differentiated blocks.
-/

public section

open MeasureTheory Filter Set SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- The constant of the pointwise bound. -/
@[expose] noncomputable def testConst (C : ℝ) : ℝ :=
  (2 ^ 9 * (partitionCount : ℝ)) * ((partitionCount : ℝ) * (chainConst C + C + 1) ^ 9)

theorem testConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ testConst C := by
  have h := chainConst_nonneg hC
  unfold testConst
  positivity

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- A function of the shape of a word is measurable. -/
theorem measurable_of_shape {f : d.Word → ℝ} (h : ∀ g g' : d.Word, g.1 = g'.1 → f g = f g') :
    Measurable f := by
  intro s _
  refine MeasurableSpace.measurableSet_iInf.2 fun a => ?_
  change MeasurableSet (Sigma.mk a ⁻¹' (f ⁻¹' s))
  have h' : Sigma.mk a ⁻¹' (f ⁻¹' s) = ∅ ∨ Sigma.mk a ⁻¹' (f ⁻¹' s) = Set.univ := by
    refine Set.eq_empty_or_nonempty (Sigma.mk a ⁻¹' (f ⁻¹' s)) |>.imp_right fun ⟨y, hy⟩ => ?_
    refine Set.eq_univ_of_forall fun z => ?_
    change f ⟨a, z⟩ ∈ s
    rw [h ⟨a, z⟩ ⟨a, y⟩ rfl]
    exact hy
  rcases h' with h' | h' <;> rw [h']
  exacts [MeasurableSet.empty, MeasurableSet.univ]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem count_le_budget (g : d.Word) : g.1.count ≤ d.budget :=
  (Finset.card_le_univ _).trans (by
    rw [Fintype.card_fin]
    exact Nat.le_of_lt_succ g.1.2.1.isLt)

/-- The weight of an inserted history which covers the site `x`, after the drop. -/
@[expose] noncomputable def siteWeight (c₀ : ℝ) (x : Site R R) (g : d.Word) : ℝ :=
  if x ∈ g.sites then Real.exp (-(c₀ / 2) * d.b * g.1.count) else 0

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem siteWeight_nonneg (c₀ : ℝ) (x : Site R R) (g : d.Word) : 0 ≤ siteWeight c₀ x g := by
  unfold siteWeight
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem siteWeight_integrable
    [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)]
    (hb : 0 ≤ d.b) (c₀ : ℝ) (x : Site R R) :
    Integrable (siteWeight (d := d) c₀ x)
      (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  have hmeas : Measurable (siteWeight (d := d) c₀ x) := by
    refine measurable_of_shape (fun g g' hgg => ?_)
    have hsit : g.sites = g'.sites := by
      simp only [Word.sites]
      rw [hgg]
    simp only [siteWeight, hsit, hgg]
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (|c₀| * d.b * d.budget)) (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (siteWeight_nonneg _ _ _)]
  unfold siteWeight
  split_ifs
  · rw [Real.exp_le_exp]
    have h1 : (g.1.count : ℝ) ≤ d.budget := by exact_mod_cast count_le_budget g
    have h2 : -(c₀ / 2) ≤ |c₀| := by
      have := neg_le_abs c₀
      have := abs_nonneg c₀
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hb) h1 (Nat.cast_nonneg _)
      (mul_nonneg (abs_nonneg _) hb)
  · exact (Real.exp_pos _).le

/-- What the estimate uses of the step, of one state and of the counting estimates. -/
structure PointData (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) (c₀ cPath α : ℝ)
    (sStar : ℕ) (M β₀ : ℝ) (r : State X Y n) : Prop where
  rules : RuleProperties d C P c₀ cPath
  smooth : RuleSmooth d C P
  incoming : Incoming d C P α sStar
  rate : 0 ≤ α
  base : r ∈ d.chart
  drop : Drop d c₀ r
  finite : IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)
  weight : ∀ g : d.Word, g.IsHistory d.cap → ∀ k (I : Fin k → X ⊕ Y) (v : Fin k → Amb n),
    k ≤ 9 → (∀ i, ‖v i‖ ≤ 1) →
    |jointJet (d.localWeight g) r I v| ≤ Real.exp (M * g.1.count)
  sum : ∀ x : Site R R, ∫ g : d.Word, siteWeight c₀ x g
    ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ β₀
  absorb : M + 729 * Real.log (growth C) ≤ c₀ / 2 * d.b
  small : β₀ ≤ 1
  nonneg : 0 ≤ β₀

/-- The common factor of all terms of the test. -/
@[expose] noncomputable def termConst (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ)
    (I : Fin m → X ⊕ Y) (γ : d.Collection) : ℝ :=
  partitionCount * ((chainConst C + C + 1) * d.b ^ (P + 1)) ^ 9 *
    growth C ^ (81 * jetLoad I γ)

variable {C c₀ cPath α M β₀ : ℝ} {P sStar : ℕ} {r : State X Y n}
  {E permitted : Set d.Word} {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {γ : d.Collection}

theorem termConst_nonneg (hp : PointData d C P c₀ cPath α sStar M β₀ r) :
    0 ≤ termConst d C P I γ := by
  have hC : 1 ≤ C := hp.rules.positive.1
  have hK := chainConst_nonneg (zero_le_one.trans hC)
  have hb : 0 ≤ d.b := zero_le_one.trans hp.rules.positive.2.1
  have hΛ : 0 ≤ growth C := zero_le_one.trans (one_le_growth hC)
  unfold termConst
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (mul_nonneg (by linarith) (pow_nonneg hb _)) _)) (pow_nonneg hΛ _)

/-- The term without insertions. -/
private theorem empty_term_le (hp : PointData d C P c₀ cPath α sStar M β₀ r)
    (hγ : Collection.Valid d.cap γ) (hsupp : ∀ g ∈ memberList γ, r ∈ d.closedSupport g)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) [Decidable (Meets I γ)]
    {A : Finset (Fin m)} (Q : Finpartition (Finset.univ \ A)) (hQ : Q.parts = ∅) :
    |insertionTerm d E permitted r I v γ Q| ≤
      termConst d C P I γ * (Real.exp (-α * d.b) + if Meets I γ then 1 else 0) := by
  have := hp.finite
  have hd := hp.rules
  have hC : 1 ≤ C := hd.positive.1
  have hb1 : 1 ≤ d.b := hd.positive.2.1
  have hb : 0 ≤ d.b := zero_le_one.trans hb1
  have hΛ := one_le_growth hC
  have hK0 := chainConst_nonneg (zero_le_one.trans hC)
  have hm : 1 ≤ m := hI.1
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hu : Collection.undo γ r ∈ d.chart := (hp.drop γ hγ hsupp).1
  have hbase := termConst_nonneg (I := I) (γ := γ) hp
  have : IsEmpty Q.parts := ⟨fun j => by simpa [hQ] using j.2⟩
  have hA : A = Finset.univ := by
    have h := Q.sup_parts
    rw [hQ, Finset.sup_empty] at h
    exact Finset.univ_subset_iff.1 (Finset.sdiff_eq_empty_iff_subset.1 h.symm)
  have hAne : A.Nonempty := by
    rw [hA]
    exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hval : insertionTerm d E permitted r I v γ Q =
      ∑ Q : Finpartition A, ∏ K ∈ Q.parts, subsetJet (fun r' => d.exponent r' γ) r I v K := by
    unfold insertionTerm
    classical
    rw [integral_unique, measureReal_def, Measure.pi_univ]
    have hall : ∀ g : Q.parts → d.Word, insertionAllowed d g E permitted r I γ :=
      fun g => ⟨fun j => isEmptyElim j, fun j => isEmptyElim j⟩
    have hins : ∀ g : Q.parts → d.Word, insertMany d g γ = γ := by
      intro g
      rw [insertMany, Finset.attach_eq_empty_iff.2 hQ, Finset.toList_empty]
      rfl
    simp [hall, hins]
  rw [hval]
  set D : ℝ := (chainConst C + C + 1) * d.b ^ (P + 1) with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hb1)
  set ε : ℝ := Real.exp (-α * d.b) with hε
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hε1 : ε ≤ 1 := by
    rw [hε, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg hp.rate hb
  have hpart : (0 : ℝ) ≤ partitionCount := Nat.cast_nonneg _
  set W : ℝ := growth C ^ (81 * jetLoad I γ) with hW
  have hW1 : 1 ≤ W := one_le_pow₀ hΛ
  have hZ : termConst d C P I γ = partitionCount * D ^ 9 * W := rfl
  rw [hZ] at hbase ⊢
  by_cases hmeet : Meets I γ
  · rw [ite_eq_left hmeet]
    have h := partition_sum_le hm9 A (subsetJet (fun r' => d.exponent r' γ) r I v)
      (β := D * growth C ^ (9 * jetLoad I γ))
      (one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ hΛ))
      fun K hK => phi_le hd hp.smooth hp.incoming hp.rate hp.base γ hγ hu hI hv hK
    have he : (D * growth C ^ (9 * jetLoad I γ)) ^ 9 = D ^ 9 * W := by
      rw [mul_pow, hW, ← pow_mul]
      congr 2
      omega
    rw [he, ← mul_assoc] at h
    exact h.trans (le_mul_of_one_le_right hbase (by linarith))
  · rw [ite_eq_right hmeet, add_zero]
    have h := partition_sum_small hm9 hAne
      (subsetJet (fun r' => d.exponent r' γ) r I v) hD1 hε0 hε1
      fun K hK => phi_small hd hp.smooth hp.incoming hp.rate hp.base γ hγ hu hI hv hmeet hK
    refine h.trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (pow_nonneg (zero_le_one.trans hD1) _)) hpart
    exact le_mul_of_one_le_left hε0 hW1

/-- P2:L2228–2233: the integrand with insertions on their closed supports. -/
private theorem integrand_le (hp : PointData d C P c₀ cPath α sStar M β₀ r)
    (hγ : Collection.Valid d.cap γ) (hsupp : ∀ g ∈ memberList γ, r ∈ d.closedSupport g)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) {A : Finset (Fin m)}
    (Q : Finpartition (Finset.univ \ A)) (g : Q.parts → d.Word)
    (hall : insertionAllowed d g E permitted r I γ) (x : Q.parts → Site R R)
    (hx : ∀ j, x j ∈ jetSites d I j.val) :
    |Real.exp (d.exponent r (insertMany d g γ) - d.exponent r γ) *
        (∑ Q' : Finpartition A, ∏ K ∈ Q'.parts,
          subsetJet (fun r' => d.exponent r' (insertMany d g γ)) r I v K) *
        ∏ j : Q.parts, subsetJet (d.localWeight (g j)) r I v j.val| ≤
      termConst d C P I γ * ∏ j, siteWeight c₀ (x j) (g j) := by
  have hd := hp.rules
  have hC : 1 ≤ C := hd.positive.1
  have hb1 : 1 ≤ d.b := hd.positive.2.1
  have hb : 0 ≤ d.b := zero_le_one.trans hb1
  have hΛ := one_le_growth hC
  have hΛ0 : 0 < growth C := zero_lt_one.trans_le hΛ
  have hK0 := chainConst_nonneg (zero_le_one.trans hC)
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hbase := termConst_nonneg (I := I) (γ := γ) hp
  set l : List d.Word := Q.parts.attach.toList.map g with hl
  have hins : insertMany d g γ = l.foldl Collection.insert γ := by
    rw [hl, List.foldl_map]
    rfl
  have hlist : ∀ a ∈ l, a.IsHistory d.cap ∧ r ∈ d.closedSupport a := by
    intro a ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨(hall.1 j).1, (hall.1 j).2.2.2.1⟩
  have hpair : l.Pairwise fun a b => a.compatible b := by
    rw [hl, List.pairwise_map]
    exact (Finset.nodup_toList _).pairwise_of_forall_ne fun j _ k _ hjk => hall.2 j k hjk
  have hcomp : ∀ a ∈ l, ∀ b ∈ memberList γ, a.compatible b := by
    intro a ha b hb'
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact (hall.1 j).2.2.2.2.2 b hb'
  obtain ⟨hvη, hsη, hdropη, hloadη⟩ := insert_list hp.drop l hlist hpair γ hγ hsupp hcomp
  set k : ℕ := ∑ j : Q.parts, (g j).1.count with hk
  have hsum : ∀ f : d.Word → ℕ, (l.map f).sum = ∑ j : Q.parts, f (g j) := by
    intro f
    rw [hl, List.map_map, Finset.univ_eq_attach, ← Finset.sum_map_toList]
    rfl
  rw [← hins] at hvη hsη hdropη hloadη
  rw [hsum] at hdropη
  rw [← hk] at hdropη
  set η := insertMany d g γ with hη
  have huη : Collection.undo η r ∈ d.chart := (hp.drop η hvη hsη).1
  have hload : jetLoad I η ≤ jetLoad I γ + 9 * k := by
    have h1 : ∀ o, load η o ≤ load γ o + k := by
      intro o
      rw [hloadη o, hsum]
      refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ => ?_) _
      split_ifs
      exacts [le_rfl, Nat.zero_le _]
    refine (Finset.sum_le_sum fun o _ => h1 o).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((card_jetBlocks_le I).trans hm9)) _
  have hexp : Real.exp (d.exponent r η - d.exponent r γ) ≤ Real.exp (-(c₀ * d.b) * k) := by
    rw [Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left hdropη hb
    simp only [StepData.exponent]
    linear_combination h
  set D : ℝ := (chainConst C + C + 1) * d.b ^ (P + 1) with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hb1)
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hpart : (0 : ℝ) ≤ partitionCount := Nat.cast_nonneg _
  set W : ℝ := growth C ^ (81 * jetLoad I γ) with hW
  have hW0 : 0 ≤ W := pow_nonneg hΛ0.le _
  have hZ : termConst d C P I γ = partitionCount * D ^ 9 * W := rfl
  rw [hZ] at hbase ⊢
  have hQ' := partition_sum_le hm9 A (subsetJet (fun r' => d.exponent r' η) r I v)
    (β := D * growth C ^ (9 * jetLoad I η))
    (one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ hΛ))
    fun K hK => phi_le hd hp.smooth hp.incoming hp.rate hp.base η hvη huη hI hv hK
  have hpow : (D * growth C ^ (9 * jetLoad I η)) ^ 9 ≤
      D ^ 9 * W * Real.exp (729 * Real.log (growth C) * k) := by
    have he : Real.exp (729 * Real.log (growth C) * k) = growth C ^ (729 * k) := by
      rw [show 729 * Real.log (growth C) * (k : ℝ) =
        ((729 * k : ℕ) : ℝ) * Real.log (growth C) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hΛ0]
    rw [mul_pow, ← pow_mul, he, hW, mul_assoc (D ^ 9), ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ (by omega)) (pow_nonneg hD0 _)
  have hw : |∏ j : Q.parts, subsetJet (d.localWeight (g j)) r I v j.val| ≤
      Real.exp (M * k) := by
    rw [Finset.abs_prod, hk, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    refine hp.weight (g j) (hall.1 j).1 _ _ _ ?_ fun _ => hv _
    exact (Finset.card_le_univ _).trans (by simpa using hm9)
  have hprod : ∏ j : Q.parts, siteWeight c₀ (x j) (g j) = Real.exp (-(c₀ / 2) * d.b * k) := by
    rw [hk, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact ite_eq_left ((hall.1 j).2.2.2.2.1 (hx j))
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hprod]
  have h1 := mul_le_mul hexp (hQ'.trans (mul_le_mul_of_nonneg_left hpow hpart))
    (abs_nonneg _) (Real.exp_pos _).le
  have h2 := mul_le_mul h1 hw (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg hpart (mul_nonneg (mul_nonneg (pow_nonneg hD0 _) hW0) (Real.exp_pos _).le)))
  refine h2.trans ?_
  have hfinal : Real.exp (-(c₀ * d.b) * k) * Real.exp (729 * Real.log (growth C) * k) *
      Real.exp (M * k) ≤ Real.exp (-(c₀ / 2) * d.b * k) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hp.absorb (Nat.cast_nonneg (α := ℝ) k)
    linear_combination h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hfinal hbase)
  ring

/-- The terms with insertions. -/
private theorem inserted_term_le (hp : PointData d C P c₀ cPath α sStar M β₀ r)
    (hγ : Collection.Valid d.cap γ) (hsupp : ∀ g ∈ memberList γ, r ∈ d.closedSupport g)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) {A : Finset (Fin m)}
    (Q : Finpartition (Finset.univ \ A)) (hQ : Q.parts.Nonempty) :
    |insertionTerm d E permitted r I v γ Q| ≤ termConst d C P I γ * β₀ := by
  have := hp.finite
  have hb : 0 ≤ d.b := zero_le_one.trans hp.rules.positive.2.1
  have hbase := termConst_nonneg (I := I) (γ := γ) hp
  have hne : ∀ j : Q.parts, (j.1).Nonempty := fun j => Q.nonempty_of_mem_parts j.2
  set x : Q.parts → Site R R := fun j => d.blockOf (I ((hne j).choose)) with hxdef
  have hx : ∀ j, x j ∈ jetSites d I j.val := fun j =>
    Finset.mem_image_of_mem _ (hne j).choose_spec
  have hbound : ∀ g : Q.parts → d.Word,
      ‖(by
        classical
        exact if insertionAllowed d g E permitted r I γ then
          Real.exp (d.exponent r (insertMany d g γ) - d.exponent r γ) *
            (∑ Q' : Finpartition A, ∏ K ∈ Q'.parts,
              subsetJet (fun r' => d.exponent r' (insertMany d g γ)) r I v K) *
            ∏ j : Q.parts, subsetJet (d.localWeight (g j)) r I v j.val
        else 0 : ℝ)‖ ≤ termConst d C P I γ * ∏ j, siteWeight c₀ (x j) (g j) := by
    intro g
    split_ifs with hall
    · rw [Real.norm_eq_abs]
      exact integrand_le hp hγ hsupp hI hv Q g hall x hx
    · rw [norm_zero]
      exact mul_nonneg hbase (Finset.prod_nonneg fun j _ => siteWeight_nonneg _ _ _)
  have hintg : Integrable (fun g : Q.parts → d.Word => ∏ j, siteWeight c₀ (x j) (g j))
      (Measure.pi fun _ => historyReference (rules := d.rules) (budget := d.budget) d.cap) :=
    Integrable.fintype_prod_dep fun j => siteWeight_integrable hb c₀ (x j)
  have h1 : |insertionTerm d E permitted r I v γ Q| ≤
      ∫ g : Q.parts → d.Word, termConst d C P I γ * ∏ j, siteWeight c₀ (x j) (g j)
        ∂Measure.pi (fun _ =>
          historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
    rw [← Real.norm_eq_abs]
    unfold insertionTerm
    exact norm_integral_le_of_norm_le (hintg.const_mul _) (ae_of_all _ hbound)
  rw [integral_const_mul, integral_fintype_prod_eq_prod] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hbase)
  have h2 : ∏ j, ∫ g, siteWeight c₀ (x j) g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap
      ≤ β₀ ^ Fintype.card Q.parts := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun g => siteWeight_nonneg _ _ _)
      fun j _ => hp.sum (x j)
  refine h2.trans (pow_le_of_le_one hp.nonneg hp.small ?_)
  rw [Fintype.card_coe]
  exact hQ.card_pos.ne'

/-- P2:L2224–2238: the pointwise bound of the test on the support of the history law. -/
theorem test_le (hp : PointData d C P c₀ cPath α sStar M β₀ r) (hI : admissibleJet I)
    (hv : ∀ i, ‖v i‖ ≤ 1) (ha : d.active E r γ) [Decidable (Meets I γ)] :
    |insertionTest d E permitted r I v γ| ≤
      testConst C * d.b ^ (9 * (P + 1)) * growth C ^ (81 * jetLoad I γ) *
        (β₀ + Real.exp (-α * d.b) + if Meets I γ then 1 else 0) := by
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  obtain ⟨hr, hγ, hmem⟩ := ha
  have hsupp : ∀ g ∈ memberList γ, r ∈ d.closedSupport g := fun g hg =>
    subset_closure (hmem g hg).2
  have hbase := termConst_nonneg (I := I) (γ := γ) hp
  set χ : ℝ := if Meets I γ then 1 else 0 with hχ
  have hχ0 : 0 ≤ χ := by
    rw [hχ]
    split_ifs <;> norm_num
  have hβ0 := hp.nonneg
  have hε0 : 0 ≤ Real.exp (-α * d.b) := (Real.exp_pos _).le
  set Z : ℝ := termConst d C P I γ * (β₀ + Real.exp (-α * d.b) + χ) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg hbase (add_nonneg (add_nonneg hβ0 hε0) hχ0)
  have hterm : ∀ (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A)),
      |insertionTerm d E permitted r I v γ Q| ≤ Z := by
    intro A Q
    rcases Q.parts.eq_empty_or_nonempty with hQ | hQ
    · exact (empty_term_le hp hγ hsupp hI hv Q hQ).trans
        (mul_le_mul_of_nonneg_left (by rw [← hχ]; linarith) hbase)
    · exact (inserted_term_le hp hγ hsupp hI hv Q hQ).trans
        (mul_le_mul_of_nonneg_left (by linarith) hbase)
  classical
  unfold insertionTest
  rw [ite_eq_left (show d.active E r γ from ⟨hr, hγ, hmem⟩)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpart : (0 : ℝ) ≤ partitionCount := Nat.cast_nonneg _
  have hinner : ∀ A : Finset (Fin m),
      |∑ Q : Finpartition (Finset.univ \ A), insertionTerm d E permitted r I v γ Q| ≤
        partitionCount * Z := by
    intro A
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun Q _ => hterm A Q).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_partition_le hm9 _) hZ0
  refine (Finset.sum_le_sum fun A _ => hinner A).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have h2 : ((2 ^ m : ℕ) : ℝ) ≤ 2 ^ 9 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two hm9
  refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg hpart hZ0)).trans (le_of_eq ?_)
  have hDpow : ((chainConst C + C + 1) * d.b ^ (P + 1)) ^ 9 =
      (chainConst C + C + 1) ^ 9 * d.b ^ (9 * (P + 1)) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm]
  rw [hZ, termConst, testConst, hDpow]
  ring

end SigmaModel.HistoryInsertionSmallness
