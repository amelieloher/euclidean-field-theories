module

public import SigmaModel.Proofs.Step.Orders.WickGrading

/-! The degree loss at a connected pair and the odd-order cancellation (L1960). -/

public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction

variable {X X' : Type}

private theorem outerDegree_add (m k : Monomial X X') :
    outerDegree (m + k) = outerDegree m + outerDegree k :=
  map_add (Finsupp.weight outerLetter) _ _

private theorem output_degree (m : Monomial X X')
    (hm : ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z)) :
    legDegree m = 2 * m.sum (fun _ k => k) ∧ outerDegree m = legDegree m := by
  have h (s : Sym2 (Leg X X')) (hs : s ∈ m.support) :
      outerLetter s = 2 ∧ legDegree (Finsupp.single s 1) = 2 := by
    obtain ⟨Y, Z, rfl⟩ := hm s hs
    exact ⟨rfl, legDegree_single _ _⟩
  have h₁ : outerDegree m = 2 * m.sum (fun _ k => k) := by
    rw [outerDegree, Finsupp.weight_apply]
    unfold Finsupp.sum
    simp only [nsmul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [(h s hs).1, mul_comm]
    simp
  have h₂ : legDegree m = 2 * m.sum (fun _ k => k) := by
    unfold legDegree Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨Y, Z, rfl⟩ := hm s hs
    change m s(Leg.out Y, Leg.out Z) * 2 = 2 * m s(Leg.out Y, Leg.out Z)
    omega
  exact ⟨h₂, h₁.trans h₂.symm⟩

theorem mean_odd_zero (n : ℕ) (C : X → X → ℝ) {d : ℕ}
    {F : Gram X X'} (hF : GramGrade d F) (hd : d % 2 = 1) :
    gramMean n C F = 0 := by
  ext m
  rw [map_zero]
  by_contra hn
  have h := mean_grade n C hF
  have hg := (h.1 m hn).1
  have hm := (output_degree m (h.2 m hn)).1
  omega

theorem mean_outer_degree (n : ℕ) (C : X → X → ℝ) {d : ℕ}
    {F : Gram X X'} (hF : DegreeLe F d) (m : Monomial X X')
    (hm : MvPowerSeries.coeff m (gramMean n C F) ≠ 0) :
    outerDegree m ≤ d := by
  have he : ∃ l, MvPowerSeries.coeff l F *
      (polyMean n C (MvPolynomial.monomial l 1)).coeff m ≠ 0 := by
    by_contra! he
    exact hm (by simp [gramMean, coeff_gramSum, MvPolynomial.coeff_coe, he])
  obtain ⟨l, hl⟩ := he
  have hhom := mean_outer_hom n C
    (MvPolynomial.isWeightedHomogeneous_monomial _ l (1 : ℝ) (rfl :
      Finsupp.weight outerLetter l = outerDegree l))
  have h := hhom (right_ne_zero_of_mul hl)
  change outerDegree m = outerDegree l at h
  rw [h]
  exact (outerDegree_le_legDegree l).trans (hF l (left_ne_zero_of_mul hl))

theorem mean_isOuterLe (n : ℕ) (C : X → X → ℝ) {d k : ℕ}
    {F : Gram X X'} (hF : DegreeLe F d) (hg : GramGrade k F) :
    (gramMean n C F).IsOuterLe (d / 2) := by
  intro m hm
  have h := (mean_grade n C hg).2 m hm
  refine ⟨h, ?_⟩
  obtain ⟨h₁, h₂⟩ := output_degree m h
  have hd := mean_outer_degree n C hF m hm
  omega

private theorem outer_support_add {m k : Monomial X X'}
    (h : ∀ s ∈ (m + k).support, IsOuter s) :
    (∀ s ∈ m.support, IsOuter s) ∧ ∀ s ∈ k.support, IsOuter s := by
  rw [Finsupp.support_add_eq_union] at h
  exact ⟨fun s hs => h s (Finset.mem_union_left _ hs),
    fun s hs => h s (Finset.mem_union_right _ hs)⟩

/-- The top external-degree coefficient of a covariance vanishes. -/
theorem cov_top_zero (n : ℕ) (C : X → X → ℝ) {d e : ℕ}
    {F H : Gram X X'} (hF : DegreeLe F d) (hH : DegreeLe H e)
    (m : Monomial X X') (hm : outerDegree m = d + e)
    (hout : ∀ s ∈ m.support, IsOuter s) :
    MvPowerSeries.coeff m (gramCov n C F H) = 0 := by
  unfold gramCov
  rw [map_sub, mean_top_coeff n C _ _ (degree_mul hF hH) m hm hout, sub_eq_zero,
    MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hEq : a + b = m := Finset.mem_antidiagonal.mp hab
  have hdeg : outerDegree a + outerDegree b = d + e := by
    rw [← outerDegree_add, hEq, hm]
  have hs : ∀ s ∈ (a + b).support, IsOuter s := by simpa [hEq] using hout
  obtain ⟨ha, hb⟩ := outer_support_add hs
  by_cases hd : outerDegree a > d
  · have hl : MvPowerSeries.coeff a F = 0 := by
      by_contra hn
      exact (not_lt_of_ge ((outerDegree_le_legDegree a).trans (hF a hn))) hd
    have hr : MvPowerSeries.coeff a (gramMean n C F) = 0 := by
      by_contra hn
      exact (not_lt_of_ge (mean_outer_degree n C hF a hn)) hd
    simp [hl, hr]
  · by_cases he : outerDegree b > e
    · have hl : MvPowerSeries.coeff b H = 0 := by
        by_contra hn
        exact (not_lt_of_ge ((outerDegree_le_legDegree b).trans (hH b hn))) he
      have hr : MvPowerSeries.coeff b (gramMean n C H) = 0 := by
        by_contra hn
        exact (not_lt_of_ge (mean_outer_degree n C hH b hn)) he
      simp [hl, hr]
    · rw [mean_top_coeff n C F d hF a (by omega) ha,
        mean_top_coeff n C H e hH b (by omega) hb]

private theorem mul_outer_support {F H : Gram X X'}
    (hF : ∀ m, MvPowerSeries.coeff m F ≠ 0 →
      ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z))
    (hH : ∀ m, MvPowerSeries.coeff m H ≠ 0 →
      ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z))
    (m : Monomial X X') (hm : MvPowerSeries.coeff m (F * H) ≠ 0) :
    ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z) := by
  rw [MvPowerSeries.coeff_mul] at hm
  obtain ⟨⟨a,b⟩, hab, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have he : a + b = m := Finset.mem_antidiagonal.mp hab
  rw [← he, Finsupp.support_add_eq_union]
  intro s hs
  exact (Finset.mem_union.mp hs).elim
    (hF a (left_ne_zero_of_mul hn) s) (hH b (right_ne_zero_of_mul hn) s)

/-- For degree at most four in each argument, the connected mean has
external degree at most six. -/
theorem cov_isOuterLe (n : ℕ) (C : X → X → ℝ)
    {F H : Gram X X'} (hF : DegreeLe F 4) (hH : DegreeLe H 4)
    (hgF : GramGrade 0 F) (hgH : GramGrade 0 H) :
    (gramCov n C F H).IsOuterLe 3 := by
  have h₁ := mean_isOuterLe n C (degree_mul hF hH) (gramGrade_mul hgF hgH)
  have h₂ := mean_isOuterLe n C hF hgF
  have h₃ := mean_isOuterLe n C hH hgH
  intro m hm
  have hb : ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z) := by
    by_cases hn : MvPowerSeries.coeff m (gramMean n C (F * H)) = 0
    · have hp : MvPowerSeries.coeff m (gramMean n C F * gramMean n C H) ≠ 0 := by
        simpa [gramCov, hn] using hm
      exact mul_outer_support (fun k hk => (h₂ k hk).1) (fun k hk => (h₃ k hk).1) m hp
    · exact (h₁ m hn).1
  refine ⟨hb, ?_⟩
  obtain ⟨hd, he⟩ := output_degree m hb
  have hdeg : outerDegree m ≤ 8 := by
    by_cases hn : MvPowerSeries.coeff m (gramMean n C (F * H)) = 0
    · have hp : MvPowerSeries.coeff m (gramMean n C F * gramMean n C H) ≠ 0 := by
        simpa [gramCov, hn] using hm
      rw [MvPowerSeries.coeff_mul] at hp
      obtain ⟨⟨a,b⟩, hab, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      have hEq : a + b = m := Finset.mem_antidiagonal.mp hab
      rw [← hEq, outerDegree_add]
      exact Nat.add_le_add (mean_outer_degree n C hF a (left_ne_zero_of_mul hn))
        (mean_outer_degree n C hH b (right_ne_zero_of_mul hn))
    · exact mean_outer_degree n C (degree_mul hF hH) m hn
  have hne : outerDegree m ≠ 8 := by
    intro heq
    apply hm
    apply cov_top_zero n C hF hH m heq
    intro s hs
    obtain ⟨Y,Z,rfl⟩ := hb s hs
    simp [IsOuter]
  omega

end SigmaModel.FormalOrders
