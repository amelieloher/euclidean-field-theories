module

public import SigmaModel.Proofs.Pin.Small.BackwardGrowth

/-! The summed gradient recurrence and square growth estimate of L4661–L4666. -/

public section

namespace SigmaModel.PinPreliminary

/-- Summing a contracting nonnegative recurrence bounds the accumulated next-step values. -/
theorem sum_contracting (k : ℕ) (D W : ℕ → ℝ) (ρ K B : ℝ)
    (hD : ∀ i ≤ k, 0 ≤ D i)
    (hB : D k ≤ B)
    (hstep : ∀ i < k, D i ≤ ρ * D (i + 1) + K * W i) :
    ∀ i ≤ k, (1 - ρ) * (∑ l ∈ Finset.Ico i k, D (l + 1)) ≤
      B + K * ∑ l ∈ Finset.Ico i k, W l := by
  have hmain : ∀ i ≤ k, D i + (1 - ρ) * (∑ l ∈ Finset.Ico i k, D (l + 1)) ≤
      B + K * ∑ l ∈ Finset.Ico i k, W l := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => simpa using hB
    | of_succ i hi ih =>
      rw [Finset.sum_eq_sum_Ico_succ_bot hi, Finset.sum_eq_sum_Ico_succ_bot hi]
      nlinarith [hstep i hi]
  intro i hi
  linarith [hmain i hi, hD i hi]

/-- A square comparison with summable weights and contracting gradient squares gives
a backward Gronwall bound on the maximal later squares. -/
theorem square_growth (ρ K R : ℝ)
    (hρ : ρ < 1) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (S H D w : ℕ → ℝ),
    (∀ i ≤ k, 0 ≤ H i ∧ 0 ≤ D i) →
    (∀ i < k, 0 ≤ w i) →
    (∀ i ≤ k, ∀ t ≥ 1, (∀ j ∈ Finset.Icc i k, S j ≤ t) → H i ≤ t) →
    D k ≤ 4 →
    (∀ i < k, D i ≤ ρ * D (i + 1) + K * (w i * H (i + 1))) →
    (∀ i ≤ k, S i ≤ R * (1 + K * ∑ l ∈ Finset.Ico i k,
      (D (l + 1) + w l * H (l + 1)))) →
    ∀ i ≤ k, H i ≤ C * Real.exp (C * ∑ l ∈ Finset.Ico i k, w l) := by
  let C := max 1 (max (R * (1 + K * (4 / (1 - ρ))))
    (R * K * (K / (1 - ρ) + 1)))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  intro k S H D w hpos hw hmax hD hstep hs
  let W (l : ℕ) := w l * H (l + 1)
  have hW l (hl : l < k) : 0 ≤ W l :=
    mul_nonneg (hw l hl) (hpos _ (Nat.succ_le_of_lt hl)).1
  have hsum j (hj : j ≤ k) :=
    sum_contracting k D W ρ K 4 (fun i hi => (hpos i hi).2) hD hstep j hj
  have hS j (hj : j ≤ k) : S j ≤ C + C * ∑ l ∈ Finset.Ico j k, W l := by
    have hgrad : (∑ l ∈ Finset.Ico j k, D (l + 1)) ≤
        (4 + K * ∑ l ∈ Finset.Ico j k, W l) / (1 - ρ) := by
      apply (le_div_iff₀ (sub_pos.mpr hρ)).mpr
      rw [mul_comm]
      exact hsum j hj
    have h0 : 0 ≤ ∑ l ∈ Finset.Ico j k, W l :=
      Finset.sum_nonneg fun l hl => hW l (Finset.mem_Ico.mp hl).2
    have hC₁ : R * (1 + K * (4 / (1 - ρ))) ≤ C :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hC₂ : R * K * (K / (1 - ρ) + 1) ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc
      S j ≤ R * (1 + K * ((∑ l ∈ Finset.Ico j k, D (l + 1)) +
          ∑ l ∈ Finset.Ico j k, W l)) := by
        simpa only [Finset.sum_add_distrib, W] using hs j hj
      _ ≤ R * (1 + K * ((4 + K * ∑ l ∈ Finset.Ico j k, W l) / (1 - ρ) +
          ∑ l ∈ Finset.Ico j k, W l)) := by gcongr
      _ = R * (1 + K * (4 / (1 - ρ))) +
          R * K * (K / (1 - ρ) + 1) * ∑ l ∈ Finset.Ico j k, W l := by
        rw [add_div]
        ring
      _ ≤ C + C * ∑ l ∈ Finset.Ico j k, W l := by gcongr
  apply PinBackwardGrowth.proof k w H C (by linarith) hw (fun i hi => (hpos i hi).1)
  intro i hi
  have h0 : 0 ≤ ∑ l ∈ Finset.Ico i k, W l :=
    Finset.sum_nonneg fun l hl => hW l (Finset.mem_Ico.mp hl).2
  apply hmax i hi _ (by nlinarith)
  intro j hj
  have hij := (Finset.mem_Icc.mp hj).1
  have hjk := (Finset.mem_Icc.mp hj).2
  refine (hS j hjk).trans ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hij)
    fun l hl _ => hW l (Finset.mem_Ico.mp hl).2

/-- Squaring a contraction with a nonnegative error retains the contraction factor. -/
theorem square_contracting {a b c ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (h : a ≤ ρ * b + c) :
    a ^ 2 ≤ ρ * b ^ 2 + c ^ 2 / (1 - ρ) := by
  have hr : 0 < 1 - ρ := sub_pos.mpr hρ'
  have hs := (sq_le_sq₀ ha (add_nonneg (mul_nonneg hρ hb) hc)).mpr h
  have hmul := mul_le_mul_of_nonneg_right hs hr.le
  have hsq := mul_nonneg hρ (sq_nonneg ((1 - ρ) * b - c))
  have hgoal : a ^ 2 * (1 - ρ) ≤ (ρ * b ^ 2 + c ^ 2 / (1 - ρ)) * (1 - ρ) := by
    rw [add_mul, div_mul_cancel₀ _ hr.ne']
    nlinarith only [hmul, hsq]
  exact le_of_mul_le_mul_right hgoal hr

end SigmaModel.PinPreliminary
