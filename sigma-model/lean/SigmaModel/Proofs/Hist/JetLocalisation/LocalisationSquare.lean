module

public import SigmaModel.Proofs.Hist.JetLocalisation.InsertionTruncation
public import SigmaModel.Proofs.Hist.JetLocalisation.FourthMoment
public import SigmaModel.Proofs.Hist.JetLocalisation.SquareError

/-! The L² comparison of the full and short tests in `HistoryJetLocalisation`, P2:L2252–2272. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryInsertionSmallness HistoryJetInsertion
open scoped ENNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {E : Set d.Word}

omit [DecidableEq X] [DecidableEq Y] in
private theorem termConst_short_le (hp : RuleProperties d C P c₀ cPath)
    (hM : 0 < M) (hm : m ≤ 9) {r : State X Y n} {γ : d.Collection}
    (hγ : d.active E r γ)
    (hno : ∀ o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s,
      γ ∉ hasLongAt d M s o) :
    termConst d C P I γ ≤
      partitionCount * ((chainConst C + C + 1) * d.b ^ (P + 1)) ^ 9 *
        Real.exp ((729 / 8 * Real.log (HistoryInsertionSmallness.growth C)) * s / M) := by
  have hc := hp.positive.1
  have hg := one_le_growth hc
  have hl := Real.log_nonneg hg
  have hN := short_jetLoad (E := E) (r := r) (I := I) (s := s) hp hM hm γ hγ.2.1
  rw [jetLoad_short_eq hp hγ hno] at hN
  have hb := zero_le_one.trans hp.positive.2.1
  have hC := zero_le_one.trans hc
  have hKC := chainConst_nonneg hC
  unfold termConst
  have hbase : 0 ≤ (chainConst C + C + 1) * d.b ^ (P + 1) :=
    mul_nonneg (by linarith) (pow_nonneg hb _)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase _))
  conv_lhs => rw [← Real.exp_log (zero_lt_one.trans_le hg), ← Real.exp_nat_mul]
  rw [Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ 81 * (9 * ((s : ℝ) / (8 * M))) * Real.log (HistoryInsertionSmallness.growth C) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) hl
    _ = _ := by ring

@[expose] noncomputable def longInsertionBound (C c₀ b : ℝ) (P : ℕ) (M : ℝ) (s : ℕ) : ℝ :=
  (2 ^ 9 : ℝ) * partitionCount ^ 2 * ((chainConst C + C + 1) * b ^ (P + 1)) ^ 9 *
    (Real.exp ((729 / 8 * Real.log (HistoryInsertionSmallness.growth C)) * s / M) *
      Real.exp (-(c₀ / 4) * b * (s / (8 * M))))

@[expose] noncomputable def deletionBound (C α b : ℝ) (P : ℕ) (M : ℝ) (s : ℕ) (a : ℕ) : ℝ :=
  (2 ^ 9 : ℝ) * partitionCount ^ 2 * shortJetBound C b P M s ^ 10 *
    (9 + C * b ^ (P + 1) * a) * Real.exp (-α * (s / 2 : ℕ))

theorem short_test_error_good (S : Setup d)
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ S.r₀)
    (hsize : SizeBound d M) (hM : 0 < M) (hs : sStar ≤ s / 2)
    (hE : MeasurableSet E) (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hsite : ∀ x : Site R R, ∫ g, siteWeight (d := d) (c₀ / 2) x g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ 1)
    {γ : d.Collection} (ha : d.active E S.r₀ γ)
    (hno : ∀ o ∈ Compact.neighbourhood (jetSites d I Finset.univ) s,
      γ ∉ hasLongAt d M s o) :
    |insertionTest d E Set.univ S.r₀ I v γ - shortInsertionTest d E S.r₀ M s I v γ| ≤
      longInsertionBound C c₀ d.b P M s + deletionBound C α d.b P M s
        (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card := by
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have h₁ := insertionTest_remove_long S hp hM hE ha hI hv hsite (s := s)
  have h₂ := insertionTest_delete_outside S hp hsize hM hs hE ha hI hv hno
  refine (abs_sub_le _ (insertionTest d E (shortHistory d M s) S.r₀ I v γ) _).trans
    (add_le_add (h₁.trans ?_) (h₂.trans_eq ?_))
  · have ht := termConst_short_le hp.rules hM hm ha hno
    unfold longInsertionBound
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (Real.exp_nonneg _))
      (mul_nonneg (pow_nonneg zero_le_two _) (Nat.cast_nonneg _))).trans_eq ?_
    ring
  · unfold deletionBound
    ring

theorem short_test_error_integral (S : Setup d)
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ S.r₀)
    (hsize : SizeBound d M) (hM : 0 < M) (hs : sStar ≤ s / 2)
    (hE : MeasurableSet E) (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hsite : ∀ x : Site R R, ∫ g, siteWeight (d := d) (c₀ / 2) x g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ 1)
    [IsProbabilityMeasure (d.π E S.r₀)]
    (hact : ∀ᵐ γ ∂d.π E S.r₀, d.active E S.r₀ γ)
    (hf : Measurable (insertionTest d E Set.univ S.r₀ I v))
    (hf' : Measurable (shortInsertionTest d E S.r₀ M s I v))
    {p U V : ℝ} (hp1 : 1 ≤ p) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hpΛ : 1458 * Real.log (HistoryInsertionSmallness.growth C ^ 2) ≤ p)
    (hmom : ∀ x, d.moment E S.r₀ x p ≤ U)
    (hbad : ∀ x, d.π E S.r₀ (hasLongAt d M s x) ≤ ENNReal.ofReal V)
    (L : ℝ) (hL : 0 < L) :
    let A := Compact.neighbourhood (jetSites d I Finset.univ) s
    let G := longInsertionBound C c₀ d.b P M s + deletionBound C α d.b P M s
      (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
    (∫ γ, |insertionTest d E Set.univ S.r₀ I v γ -
      shortInsertionTest d E S.r₀ M s I v γ| ^ 2 ∂d.π E S.r₀) ≤
      G ^ 2 + L ^ 2 * A.card * V + (6 * (testConst C * d.b ^ (9 * (P + 1)))) ^ 4 *
        (1 + 9 * U) / L ^ 2 := by
  let μ := d.π E S.r₀
  let A := Compact.neighbourhood (jetSites d I Finset.univ) s
  let F := fun γ => insertionTest d E Set.univ S.r₀ I v γ -
    shortInsertionTest d E S.r₀ M s I v γ
  let B := ⋃ x ∈ A, hasLongAt d M s x
  let G := longInsertionBound C c₀ d.b P M s + deletionBound C α d.b P M s
    (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
  have hB : MeasurableSet B :=
    MeasurableSet.biUnion A.finite_toSet.countable fun x _ => measurableSet_hasLongAt M s x
  have hC := hp.rules.positive.1
  have hC₀ := zero_le_one.trans hC
  have hb := zero_le_one.trans hp.rules.positive.2.1
  have hKC := chainConst_nonneg hC₀
  have hD := zero_le_one.trans (one_le_shortJetBound (P := P) (s := s) hC
    hp.rules.positive.2.1 hM)
  have hG : 0 ≤ G := by
    unfold G longInsertionBound deletionBound
    have hc9 : 0 ≤ (chainConst C + C + 1) * d.b ^ (P + 1) :=
      mul_nonneg (by linarith) (pow_nonneg hb _)
    have hcoeff : 0 ≤ (2 ^ 9 : ℝ) * partitionCount ^ 2 :=
      mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)
    exact add_nonneg
      (mul_nonneg (mul_nonneg hcoeff (pow_nonneg hc9 _))
        (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg hcoeff (pow_nonneg hD _)) (by positivity))
        (Real.exp_nonneg _))
  have hgood : ∀ᵐ γ ∂μ, γ ∉ B → |F γ| ≤ G := by
    filter_upwards [hact] with γ hγ hn
    refine short_test_error_good S hp hsize hM hs hE hI hv hsite hγ ?_
    intro x hx h
    exact hn (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, h⟩⟩)
  have hbr : μ.real B ≤ (A.card : ℝ) * V := by
    have hbn := (measure_biUnion_finset_le A (hasLongAt d M s) (μ := μ)).trans
      (Finset.sum_le_sum fun x _ => hbad x)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hbn
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbn
  obtain ⟨hint, hbound⟩ := insertionTest_error_fourthMoment hp hI hv hact hf hf' hp1 hU hpΛ hmom
  simp only [sq_abs]
  refine (integral_sq_le_of_fourth_on_exception hB F hG hL hint hgood).trans ?_
  exact add_le_add (add_le_add le_rfl (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbr (sq_nonneg _)))
    (div_le_div_of_nonneg_right hbound (sq_nonneg _))

theorem short_test_error_integral_small {r : State X Y n}
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r)
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) [IsProbabilityMeasure (d.π E r)]
    (hact : ∀ᵐ γ ∂d.π E r, d.active E r γ)
    (hf : Measurable (insertionTest d E Set.univ r I v))
    (hf' : Measurable (shortInsertionTest d E r M s I v))
    {p U : ℝ} (hp1 : 1 ≤ p) (hU : 0 ≤ U)
    (hpΛ : 1458 * Real.log (HistoryInsertionSmallness.growth C ^ 2) ≤ p)
    (hmom : ∀ x, d.moment E r x p ≤ U) :
    (∫ γ, |insertionTest d E Set.univ r I v γ -
      shortInsertionTest d E r M s I v γ| ^ 2 ∂d.π E r) ≤
      1 + (6 * (testConst C * d.b ^ (9 * (P + 1)))) ^ 4 * (1 + 9 * U) := by
  let f := fun γ => insertionTest d E Set.univ r I v γ - shortInsertionTest d E r M s I v γ
  obtain ⟨hi, hbound⟩ :=
    insertionTest_error_fourthMoment hp hI hv hact hf hf' hp1 hU hpΛ hmom
  simp only [sq_abs]
  have h := integral_sq_le_of_fourth_on_exception (μ := d.π E r)
    (A := Set.univ) MeasurableSet.univ f le_rfl zero_lt_one hi
    (ae_of_all _ fun γ h => (h (Set.mem_univ γ)).elim)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul, zero_add, div_one] at h
  exact h.trans (add_le_add_right hbound _)

end SigmaModel.HistoryJetLocalisation

