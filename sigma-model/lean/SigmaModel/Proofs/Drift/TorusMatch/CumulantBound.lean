module

public import SigmaModel.Proofs.Drift.TorusMatch.MomentCompare

/-!
# Summing the finite connected moment errors, L2238–L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical MeasureTheory

variable {Z O : Type} [MeasurableSpace Z] {μ : Measure Z}

/-- A common family of integrable retained terms, with the bounds needed
for the connected covariance comparison. -/
structure RetainedSamples (μ : Measure Z) (S : Finset O) (y : O)
    (K ε : ℝ) (b : Z → ℝ) (F G : O → ℕ → Z → ℝ) : Prop where
  K_nonneg : 0 ≤ K
  ε_nonneg : 0 ≤ ε
  nonneg : ∀ z, 0 ≤ b z
  b_int : Integrable b μ
  b_sq_int : Integrable (fun z => b z ^ 2) μ
  origin : y ∈ S
  intF : ∀ o ∈ S, ∀ j ≤ 5, Integrable (F o j) μ
  intG : ∀ o ∈ S, ∀ j ≤ 5, Integrable (G o j) μ
  prodF : ∀ o ∈ S, ∀ i ≤ 5, ∀ j ≤ 5, Integrable (fun z => F y i z * F o j z) μ
  prodG : ∀ o ∈ S, ∀ i ≤ 5, ∀ j ≤ 5, Integrable (fun z => G y i z * G o j z) μ
  boundF : ∀ o ∈ S, ∀ j ≤ 5, ∀ z, |F o j z| ≤ K*b z
  boundG : ∀ o ∈ S, ∀ j ≤ 5, ∀ z, |G o j z| ≤ K*b z
  error : ∀ o ∈ S, ∀ j ≤ 5, ∀ z, |F o j z - G o j z| ≤ ε*b z

noncomputable def retainedCumulant (μ : Measure Z) (S : Finset O) (y : O)
    (j : ℕ) (F : O → ℕ → Z → ℝ) : ℝ :=
  -(∫ z, F y j z ∂μ) - (1 / 2 : ℝ) * ∑ o ∈ S, ∑ a ∈ Finset.antidiagonal j,
    ((∫ z, F y a.1 z * F o a.2 z ∂μ) -
      (∫ z, F y a.1 z ∂μ) * (∫ z, F o a.2 z ∂μ))

private theorem sample_pair_error {S : Finset O} {y : O} {K ε : ℝ} {b : Z → ℝ}
    {F G : O → ℕ → Z → ℝ} (h : RetainedSamples μ S y K ε b F G)
    (o : O) (ho : o ∈ S) (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) :
    |((∫ z, F y i z * F o j z ∂μ) - (∫ z, F y i z ∂μ)*(∫ z, F o j z ∂μ)) -
      ((∫ z, G y i z * G o j z ∂μ) - (∫ z, G y i z ∂μ)*(∫ z, G o j z ∂μ))| ≤
      2*K*ε*((∫ z, b z ^ 2 ∂μ) + (∫ z, b z ∂μ)^2) :=
  covariance_error h.K_nonneg h.ε_nonneg h.nonneg h.b_int h.b_sq_int
    (h.intF y h.origin i hi) (h.intG y h.origin i hi) (h.intF o ho j hj) (h.intG o ho j hj)
    (h.prodF o ho i hi j hj) (h.prodG o ho i hi j hj)
    (h.boundG y h.origin i hi) (h.boundF o ho j hj)
    (h.error y h.origin i hi) (h.error o ho j hj)

/-- The sum of the ordered connected pair errors retains the factor one
half and costs at most six order splits per origin. -/
theorem retained_cumulant_error {S : Finset O} {y : O} {K ε : ℝ} {b : Z → ℝ}
    {F G : O → ℕ → Z → ℝ} (h : RetainedSamples μ S y K ε b F G) (j : ℕ) (hj : j ≤ 5) :
    |retainedCumulant μ S y j F - retainedCumulant μ S y j G| ≤
      ε*((∫ z, b z ∂μ) + 6*S.card*K*((∫ z, b z^2 ∂μ) + (∫ z, b z ∂μ)^2)) := by
  let M₁ := ∫ z, b z ∂μ
  let M₂ := ∫ z, b z^2 ∂μ
  let cov (H : O → ℕ → Z → ℝ) (o : O) (a : ℕ × ℕ) :=
    (∫ z, H y a.1 z * H o a.2 z ∂μ) -
      (∫ z, H y a.1 z ∂μ) * (∫ z, H o a.2 z ∂μ)
  have hm := mean_error (h.intF y h.origin j hj) (h.intG y h.origin j hj)
    (h.b_int.const_mul ε) (h.error y h.origin j hj)
  rw [integral_const_mul] at hm
  have hB : 0 ≤ 2*K*ε*(M₂+M₁^2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.K_nonneg) h.ε_nonneg)
      (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  have hp : |∑ o ∈ S, ∑ a ∈ Finset.antidiagonal j, (cov F o a-cov G o a)| ≤
      6*S.card*(2*K*ε*(M₂+M₁^2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ o ∈ S, ∑ a ∈ Finset.antidiagonal j, (2*K*ε*(M₂+M₁^2)) := by
        apply Finset.sum_le_sum
        intro o ho
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro a ha
        have hj' := Finset.mem_antidiagonal.mp ha
        exact sample_pair_error h o ho a.1 a.2 (by omega) (by omega)
      _ = S.card*(j+1 : ℕ)*(2*K*ε*(M₂+M₁^2)) := by
        simp [Finset.Nat.card_antidiagonal]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hB
        have hj' : (j+1 : ℝ) ≤ 6 := by exact_mod_cast (show j+1 ≤ 6 by omega)
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg S.card)]
  unfold retainedCumulant
  change |(-(∫ z, F y j z ∂μ) - (1/2 : ℝ)*∑ o ∈ S, ∑ a ∈ Finset.antidiagonal j, cov F o a) -
      (-(∫ z, G y j z ∂μ) - (1/2 : ℝ)*∑ o ∈ S, ∑ a ∈ Finset.antidiagonal j, cov G o a)| ≤ _
  rw [show - (∫ z, F y j z ∂μ) - (1/2 : ℝ)*∑ o ∈ S, ∑ a ∈ Finset.antidiagonal j, cov F o a -
        (- (∫ z, G y j z ∂μ) - (1/2 : ℝ)*∑ o ∈ S, ∑ a ∈ Finset.antidiagonal j, cov G o a) =
      -((∫ z, F y j z ∂μ) - ∫ z, G y j z ∂μ) -
        (1/2 : ℝ) * ∑ o ∈ S, ∑ a ∈ Finset.antidiagonal j, (cov F o a-cov G o a) by
      simp only [Finset.sum_sub_distrib]
      ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  calc
    _ ≤ ε*M₁ + (1/2)* (6*S.card*(2*K*ε*(M₂+M₁^2))) :=
      add_le_add hm (mul_le_mul_of_nonneg_left hp (by norm_num))
    _ = _ := by dsimp [M₁,M₂]; ring

end SigmaModel.DriftTorusMatch
