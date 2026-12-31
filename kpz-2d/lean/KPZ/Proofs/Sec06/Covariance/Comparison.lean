module

public import KPZ.Proofs.Sec06.Covariance.CovariancePolynomial
import KPZ.Proofs.Sec06.Covariance.SignedTests
import KPZ.Proofs.Sec06.Futures.Variation

/-! Gaussian tails of the planar signed coefficients control the part of each
ratio test outside the central quarter, Step 4 of the proof of Lemma 6.10. -/

open Finset MeasureTheory
open scoped ENNReal

namespace KPZ.CovarianceExpansion

private theorem abs_prod_difference {I : Type} (s : Finset I) (f g : I → ℝ)
    {U D : ℝ} (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hf : ∀ i ∈ s, |f i| ≤ U) (hg : ∀ i ∈ s, |g i| ≤ U)
    (hd : ∀ i ∈ s, |f i - g i| ≤ U * D) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * U ^ s.card * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (mem_insert_self _ _)
    have hga := hg a (mem_insert_self _ _)
    have hda := hd a (mem_insert_self _ _)
    have hf' (i : I) (hi : i ∈ s) := hf i (mem_insert_of_mem hi)
    have hg' (i : I) (hi : i ∈ s) := hg i (mem_insert_of_mem hi)
    have hd' (i : I) (hi : i ∈ s) := hd i (mem_insert_of_mem hi)
    have hp : |∏ i ∈ s, g i| ≤ U ^ s.card := by
      rw [abs_prod, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) hg'
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    rw [show f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
      f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * (∏ i ∈ s, g i) by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    refine (add_le_add (mul_le_mul hfa (ih hf' hg' hd') (abs_nonneg _) hU)
      (mul_le_mul hda hp (abs_nonneg _) (mul_nonneg hU hD))).trans_eq ?_
    push_cast
    rw [pow_succ]
    ring

private theorem gaussian_test_bound {N : ℕ} (σ : SignedMeasure (Fin N → Plane))
    (C W : ℝ) (hC : 0 < C) (hW : 0 ≤ W)
    (hσ : ∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i : Fin N, ‖X i‖) ^ 2 / C))
      ∂σ.totalVariation ≤ ENNReal.ofReal C)
    (f : (Fin N → Plane) → ℝ)
    (hf : ∀ X, |f X| ≤ W * Real.exp ((⨆ i : Fin N, ‖X i‖) ^ 2 / C)) :
    |integrateSigned σ f| ≤ W * C := by
  have he := VectorMeasure.enorm_integral_le_lintegral_enorm
    (μ := σ) (B := ContinuousLinearMap.mul ℝ ℝ) (f := f)
  simp only [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one, one_mul,
    ← SignedMeasure.totalVariation_eq_variation, Real.norm_eq_abs] at he
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW hC.le)).mp
  refine he.trans ((lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hf X)).trans ?_)
  simp only [ENNReal.ofReal_mul hW]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right hσ _

/-- A pointwise comparison on the central quarter plus a Gaussian moment
gives the comparison after integration against a signed planar coefficient. -/
public theorem signed_product_test_comparison {N : ℕ} {l : ℝ≥0∞}
    (σ τ : SignedMeasure (Fin N → Plane))
    {C U D R : ℝ} (hC : 0 < C) (hU : 1 ≤ U) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hl : 1 ≤ l.toReal)
    (hTV : weightedVariation 1 (σ - τ.map (projectPositions l)) ≤ ENNReal.ofReal R)
    (hGauss : ∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i : Fin N, ‖X i‖) ^ 2 / C))
      ∂τ.totalVariation ≤ ENNReal.ofReal C)
    (f g : Fin N → Plane → ℝ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ U)
    (hg : ∀ i, Measurable (g i) ∧ ∀ x, |g i x| ≤ U)
    (hclose : ∀ i x, ‖x‖ ≤ l.toReal / 4 → |f i x - g i x| ≤ U * (D / l.toReal ^ 2)) :
    let F := fun X : Fin N → Plane => ∏ i, f i (X i)
    let G := fun X : Fin N → Plane => ∏ i, g i (X i)
    |integrateSigned σ F - integrateSigned τ G| ≤
      U ^ N * (R + C * ((N : ℝ) * D + 32 * C) / l.toReal ^ 2) := by
  intro F G
  let L := l.toReal
  let M := U ^ N
  let A := (N : ℝ) * D + 32 * C
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hM : 0 ≤ M := pow_nonneg (zero_le_one.trans hU) _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨hFm, hFp, hFb⟩ := productTest f hf
  have hGm : Measurable G := Finset.measurable_prod _ fun i _ => (hg i).1.comp (measurable_pi_apply i)
  have hGb (X : Fin N → Plane) : |G X| ≤ M := by
    unfold G
    rw [abs_prod]
    simpa only [M, prod_const, card_univ, Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun i _ => abs_nonneg (g i (X i))) (fun i _ => (hg i).2 (X i))
  have hmap : integrateSigned (τ.map (projectPositions l)) F = integrateSigned τ F := by
    rw [Futures.integrateSigned_map_bounded τ (Futures.measurable_project l N) hFm hFb,
      Futures.periodic_comp_project hFp]
  have hσ : |integrateSigned σ F - integrateSigned τ F| ≤ M * R := by
    rw [← hmap, ← VectorMeasure.integral_sub_vectorMeasure
      (Futures.signedIntegrable_bounded σ hFm hFb)
      (Futures.signedIntegrable_bounded (τ.map (projectPositions l)) hFm hFb)]
    exact signed_test_bound _ hM hR hFb hTV
  have hG (X : Fin N → Plane) :
      |F X - G X| ≤ (M * A / L ^ 2) * Real.exp ((⨆ i : Fin N, ‖X i‖) ^ 2 / C) := by
    let x := ⨆ i : Fin N, ‖X i‖
    have hexp : 1 ≤ Real.exp (x ^ 2 / C) := Real.one_le_exp (by positivity)
    by_cases hnear : ∀ i : Fin N, ‖X i‖ ≤ L / 4
    · have he := abs_prod_difference univ (fun i => f i (X i)) (fun i => g i (X i))
        (zero_le_one.trans hU) (div_nonneg hD (sq_nonneg _))
        (fun i _ => (hf i).2.2 (X i)) (fun i _ => (hg i).2 (X i))
        (fun i _ => hclose i (X i) (hnear i))
      simp only [card_univ, Fintype.card_fin] at he
      apply he.trans
      calc
        _ = M * ((N : ℝ) * D) / L ^ 2 := by dsimp [M]; ring
        _ ≤ M * A / L ^ 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM) (sq_nonneg _)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hexp
    · obtain ⟨i, hi⟩ := not_forall.mp hnear
      have hxi : ‖X i‖ ≤ x := le_ciSup (Finite.bddAbove_range (fun j : Fin N => ‖X j‖)) i
      have hx : L / 4 ≤ x := (lt_of_not_ge hi).le.trans hxi
      have hx₀ : 0 ≤ L / 4 := by positivity
      have hxs := pow_le_pow_left₀ hx₀ hx 2
      have hXE : L ^ 2 / (16 * C) ≤ Real.exp (x ^ 2 / C) := by
        calc
          _ ≤ x ^ 2 / C := by
            rw [show L ^ 2 / (16 * C) = (L / 4) ^ 2 / C by ring]
            exact div_le_div_of_nonneg_right hxs hC.le
          _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      calc
        |F X - G X| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hFb X, hGb X])
        _ = (M * (32 * C) / L ^ 2) * (L ^ 2 / (16 * C)) := by field_simp [hC.ne', hL.ne']; ring
        _ ≤ _ := mul_le_mul
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hM) (sq_nonneg _))
          hXE (by positivity) (by positivity)
  have hτ : |integrateSigned τ F - integrateSigned τ G| ≤ (M * A / L ^ 2) * C := by
    rw [← signed_integral_sub_test τ hFm hGm hFb hGb]
    exact gaussian_test_bound τ C _ hC (by positivity) hGauss _ hG
  calc
    _ = |(integrateSigned σ F - integrateSigned τ F) +
        (integrateSigned τ F - integrateSigned τ G)| := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := (add_le_add hσ hτ).trans_eq (by dsimp only [M, A, L]; ring)

end KPZ.CovarianceExpansion
