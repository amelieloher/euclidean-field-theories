module

public import SigmaModel.Proofs.Step.Orders.StepGrading
public import SigmaModel.Proofs.Step.Orders.WickOrders
public import SigmaModel.Proofs.Step.Expectation.Degree
public import SigmaModel.Proofs.Step.Orders.OrderAlgebra

/-! Reduction of the logarithm to its second and fourth coefficients (L1930–L1933, L1960). -/

public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X')

private theorem term_grade (j : ℕ) (Y : X') : GramGrade j (I.term j Y) :=
  gramGrade_congr (exponent_grade I Y (j + 2)) (by omega)

private theorem term_degree (j : ℕ) (Y : X') : DegreeLe (I.term j Y) (j + 2) :=
  fun m hm => (FormalDegree.proof X X' I Y m).1 (j + 2) hm

private theorem mean_odd (j : ℕ) (hj : j % 2 = 1) (Y : X') :
    I.avgNoise (I.term j Y) = 0 :=
  mean_odd_zero I.n I.ops.cov (term_grade I j Y) hj

private theorem cov_odd (j k : ℕ) (h : (j + k) % 2 = 1) (Y Z : X') :
    gramCov I.n I.ops.cov (I.term j Y) (I.term k Z) = 0 := by
  unfold gramCov
  rw [mean_odd_zero I.n I.ops.cov (gramGrade_mul (term_grade I j Y)
    (term_grade I k Z)) h]
  change 0 - I.avgNoise (I.term j Y) * I.avgNoise (I.term k Z) = 0
  have h' : j % 2 = 1 ∨ k % 2 = 1 := by omega
  rcases h' with hj | hk
  · rw [mean_odd I j hj Y, zero_mul, sub_zero]
  · rw [mean_odd I k hk Z, mul_zero, sub_zero]

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem gramMean_zero (n : ℕ) (C : X → X → ℝ) :
    gramMean n C (0 : Gram X X') = 0 := by simp [gramMean, gramSum_zero]

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem gramCov_zero_left (n : ℕ) (C : X → X → ℝ) (F : Gram X X') :
    gramCov n C 0 F = 0 := by simp [gramCov, gramMean_zero]

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem gramCov_zero_right (n : ℕ) (C : X → X → ℝ) (F : Gram X X') :
    gramCov n C F 0 = 0 := by simp [gramCov, gramMean_zero]

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem outer_neg {F : Gram X X'} {h : ℕ} (hF : F.IsOuterLe h) :
    (-F).IsOuterLe h := fun m hm => hF m (by simpa using hm)

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem outer_sub {F H : Gram X X'} {h : ℕ}
    (hF : F.IsOuterLe h) (hH : H.IsOuterLe h) : (F - H).IsOuterLe h := by
  intro m hm
  by_cases hn : MvPowerSeries.coeff m F = 0
  · exact hH m (by simpa [hn] using hm)
  · exact hF m hn

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem outer_smul {F : Gram X X'} {h : ℕ} (hF : F.IsOuterLe h) (z : ℝ) :
    (z • F).IsOuterLe h := by
  intro m hm
  rw [MvPowerSeries.coeff_smul] at hm
  exact hF m (right_ne_zero_of_mul hm)

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem outer_tsum {ι : Type*} {F : ι → Gram X X'} {h : ℕ}
    (hF : ∀ i, (F i).IsOuterLe h) : (gramSum F).IsOuterLe h := by
  intro m hm
  have he : ∃ i, MvPowerSeries.coeff m (F i) ≠ 0 := by
    by_contra! he
    exact hm (by simp [coeff_gramSum, he])
  obtain ⟨i, hi⟩ := he
  exact hF i m hi

private theorem low_term_zero (h : ∀ Y, Starts 4 (I.exponentAt Y)) {j : ℕ}
    (hj : j < 2) (Y : X') : I.term j Y = 0 :=
  h Y (j + 2) (by omega)

private theorem pair_zero (h : ∀ Y, Starts 4 (I.exponentAt Y)) (m : ℕ)
    (hm : m < 4 ∨ m % 2 = 1) (Y Z : X') :
    ∑ p ∈ Finset.antidiagonal m, gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  by_cases h₁ : p.1 < 2
  · rw [low_term_zero I h h₁, gramCov_zero_left]
  · by_cases h₂ : p.2 < 2
    · rw [low_term_zero I h h₂, gramCov_zero_right]
    · exact cov_odd I _ _ (by omega) Y Z

private theorem pair_four (h : ∀ Y, Starts 4 (I.exponentAt Y)) (Y Z : X') :
    ∑ p ∈ Finset.antidiagonal 4, gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z) =
      gramCov I.n I.ops.cov (I.term 2 Y) (I.term 2 Z) := by
  rw [Finset.sum_eq_single (2,2)]
  · intro p hp hn
    have he := Finset.mem_antidiagonal.mp hp
    by_cases h₁ : p.1 < 2
    · rw [low_term_zero I h h₁, gramCov_zero_left]
    · have h₂ : p.2 < 2 := by
        by_contra! h₂
        exact hn (Prod.ext (by omega) (by omega))
      rw [low_term_zero I h h₂, gramCov_zero_right]
  · simp

theorem low_orders (h : ∀ Y, Starts 4 (I.exponentAt Y)) (Y : X') :
    I.avgNoise (I.term 3 Y) = 0 ∧ I.avgNoise (I.term 5 Y) = 0 ∧
    (∀ Z, gramCov I.n I.ops.cov (I.term 2 Y) (I.term 3 Z) = 0 ∧
      gramCov I.n I.ops.cov (I.term 3 Y) (I.term 2 Z) = 0) ∧
    (∀ m ∈ ({0, 1, 3, 5} : Finset ℕ), I.lowCoef m Y = 0) ∧
    I.lowCoef 2 Y = I.second Y ∧ I.lowCoef 4 Y = I.fourth Y ∧
    (I.second Y).IsOuterLe 2 ∧ (I.fourth Y).IsOuterLe 3 := by
  refine ⟨mean_odd I 3 rfl Y, mean_odd I 5 rfl Y,
    fun Z => ⟨cov_odd I 2 3 rfl Y Z, cov_odd I 3 2 rfl Y Z⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have he : m < 2 ∨ m % 2 = 1 := by
      simp at hm
      omega
    unfold FormalInput.lowCoef
    simp only [pair_zero I h m (by omega) Y, gramSum_zero, smul_zero, sub_zero]
    rcases he with he | he
    · simp [low_term_zero I h he, FormalInput.avgNoise, gramMean_zero]
    · simp [mean_odd I m he]
  · unfold FormalInput.lowCoef FormalInput.second
    simp only [pair_zero I h 2 (by decide) Y, gramSum_zero, smul_zero, sub_zero]
  · unfold FormalInput.lowCoef FormalInput.fourth
    simp only [pair_four I h Y]
  · exact outer_neg (mean_isOuterLe I.n I.ops.cov (term_degree I 2 Y) (term_grade I 2 Y))
  · unfold FormalInput.fourth FormalInput.avgNoise
    apply outer_sub
    · exact outer_neg (mean_isOuterLe I.n I.ops.cov (term_degree I 4 Y) (term_grade I 4 Y))
    · apply outer_smul
      apply outer_tsum
      intro Z
      exact cov_isOuterLe I.n I.ops.cov (term_degree I 2 Y) (term_degree I 2 Z)
        (gramGrade_congr (term_grade I 2 Y) (by decide))
        (gramGrade_congr (term_grade I 2 Z) (by decide))

end SigmaModel.FormalOrders

