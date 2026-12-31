module

public import Phi44.Proofs.Foundations.GPPS.Limit.FreeLeftTest

/-! # Mixing with the product of repeated bond factors -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

public theorem spinPolynomial_bond_product {ι : Type*}
    (I : Finset ι) (u : ι → Site × Fin 4) :
    (fun φ => ∏ i ∈ I, bondValue (u i) φ) ∈ spinPolynomials := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    change (1 : Field → ℝ) ∈ spinPolynomials
    exact spinPolynomial_one
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact spinPolynomial_mul
      (spinPolynomial_mul (spinPolynomial_eval _) (spinPolynomial_eval _)) ih

private noncomputable def copyStep (d n : ℕ) : ℝ := ((n : ℝ) + (d : ℝ) + 1)⁻¹

private theorem copyStep_pos (d n : ℕ) : 0 < copyStep d n := by unfold copyStep; positivity

private theorem copyStep_card_le_one (d n : ℕ) : copyStep d n * (d : ℝ) ≤ 1 := by
  rw [copyStep, inv_mul_eq_div, div_le_one (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) n]

private theorem copyStep_le_one (d n : ℕ) : copyStep d n ≤ 1 := by
  unfold copyStep
  exact inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) n])

private theorem copyStep_tendsto (d : ℕ) :
    Tendsto (copyStep d) atTop (𝓝 0) := by
  have H : Tendsto (fun n : ℕ => (n : ℝ) + (d : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact tendsto_inv_atTop_zero.comp H

private noncomputable def diffTest {ι : Type*} (I : Finset ι)
    (E : Finset (Site × Fin 4)) (u : ι → Site × Fin 4) (n : ℕ) (φ : Field) : ℝ :=
  (∏ i ∈ I, expDifference (copyStep I.card n) (bondValue (u i) φ)) *
    Real.exp (weakeningLog E (fun _ => 1) φ)

private theorem expRemoval_abs_le (E : Finset (Site × Fin 4)) (φ : Field) :
    |Real.exp (weakeningLog E (fun _ => 1) φ)| ≤
      Real.exp ((E.card : ℝ) * spinSquares (bondSites E) φ) := by
  simpa only [one_mul, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one] using
    (weakeningExp_envelope E (fun _ => 1)).2.2.2 φ

private theorem diffTest_bounds {ι : Type*} (I : Finset ι)
    (E : Finset (Site × Fin 4)) (u : ι → Site × Fin 4) (hu : ∀ i ∈ I, u i ∈ E) (n : ℕ) :
    let V := bondSites E
    let C : ℝ := 3 * I.card + E.card
    let B : ℝ := (4 : ℝ) ^ I.card
    let f (φ : Field) := (∏ i ∈ I, bondValue (u i) φ) * Real.exp (weakeningLog E (fun _ => 1) φ)
    SpinEnvelope V B C (diffTest I E u n) ∧
      SpinEnvelope V (copyStep I.card n * I.card * B) C (f - diffTest I E u n) := by
  intro V C B f
  let h := copyStep I.card n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hm : Measurable (diffTest I E u n) := by unfold diffTest expDifference bondValue weakeningLog; fun_prop
  have hf : Measurable f := by unfold f bondValue weakeningLog; fun_prop
  refine ⟨⟨hB, hC, hm, fun φ => ?_⟩,
    ⟨mul_nonneg (mul_nonneg (copyStep_pos _ _).le (Nat.cast_nonneg _)) hB,
      hC, hf.sub hm, fun φ => ?_⟩⟩
  · have hb : |∏ i ∈ I, expDifference h (bondValue (u i) φ)| ≤
        (4 * Real.exp (3 * spinSquares V φ)) ^ I.card := by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi =>
        (expDifference_envelope (copyStep_pos _ _) (copyStep_le_one _ _)
          (spinSquares_nonneg V φ) (bondValue_le_spinSquares (hu i hi) φ)).2.1)
    rw [diffTest, abs_mul]
    refine (mul_le_mul hb (expRemoval_abs_le E φ) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, show
      (I.card : ℝ) * (3 * spinSquares V φ) + E.card * spinSquares V φ =
        C * spinSquares V φ by dsimp [C]; ring]
  · have hb := product_expDifference_error I (fun i => bondValue (u i) φ)
      (copyStep_pos I.card n) (copyStep_le_one I.card n) (spinSquares_nonneg V φ)
      (fun i hi => bondValue_le_spinSquares (hu i hi) φ)
    change |(∏ i ∈ I, bondValue (u i) φ) * _ -
      (∏ i ∈ I, expDifference h (bondValue (u i) φ)) * _| ≤ _
    rw [← sub_mul, abs_mul, abs_sub_comm]
    refine (mul_le_mul hb (expRemoval_abs_le E φ) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (copyStep_pos _ _).le (Nat.cast_nonneg _)) (by positivity))).trans_eq ?_
    rw [mul_assoc, mul_pow, ← Real.exp_nat_mul, mul_assoc ((4 : ℝ) ^ I.card),
      ← Real.exp_add, show
      (I.card : ℝ) * (3 * spinSquares V φ) + E.card * spinSquares V φ =
        C * spinSquares V φ by dsimp [C]; ring, mul_assoc (_ * _) B]

private theorem covariance_finset_right {ι : Type*} (ν : Measure Field)
    (I : Finset ι) (f : Field → ℝ) (H : ι → Field → ℝ)
    (hi : ∀ i ∈ I, Integrable (H i) ν)
    (hp : ∀ i ∈ I, Integrable (fun φ => f φ * H i φ) ν) :
    spinCov ν f (fun φ => ∑ i ∈ I, H i φ) = ∑ i ∈ I, spinCov ν f (H i) := by
  simp only [spinCov, Finset.mul_sum, integral_finsetSum I hi, integral_finsetSum I hp,
    Finset.sum_sub_distrib]

/-- Covariance decay for the exact bond tests. Repetition in the list of
removed factors is unrestricted, so odd edge multiplicities are included. -/
public theorem free_full_tests_mixing (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {M : Field → ℝ} (hM : M ∈ spinPolynomials)
    {ι : Type*} (I : Finset ι) (u : ι → Site × Fin 4)
    (E F : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) (hu : ∀ i ∈ I, u i ∈ F) :
    let f (φ : Field) := M φ * Real.exp (weakeningLog E w φ)
    let h (φ : Field) := (∏ i ∈ I, bondValue (u i) φ) * Real.exp (weakeningLog F (fun _ => 1) φ)
    Tendsto (fun a : Site => spinCov (freeState g lam) f (h ∘ shiftField a)) cofinite (𝓝 0) := by
  classical
  intro f h
  obtain ⟨_, _, _, hE⟩ := spinPolynomial_envelope hM
  have he := hE.mul (weakeningExp_envelope E w)
  have hh : SpinEnvelope (bondSites F) (4 ^ I.card) (3 * I.card + F.card) h := by
    refine ⟨by positivity, by positivity, ?_, fun φ => ?_⟩
    · unfold h bondValue weakeningLog
      fun_prop
    have H : |∏ i ∈ I, bondValue (u i) φ| ≤
        (4 * Real.exp (3 * spinSquares (bondSites F) φ)) ^ I.card := by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi =>
        (expDifference_envelope (hh := zero_lt_one) le_rfl (spinSquares_nonneg _ _)
          (bondValue_le_spinSquares (hu i hi) φ)).1)
    dsimp only [h]
    rw [abs_mul]
    refine (mul_le_mul H (expRemoval_abs_le F φ) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, show
      (I.card : ℝ) * (3 * spinSquares (bondSites F) φ) + F.card * spinSquares (bondSites F) φ =
        (3 * I.card + F.card) * spinSquares (bondSites F) φ by ring]
  have hr : Tendsto (fun n => copyStep I.card n * (I.card : ℝ) * (4 : ℝ) ^ I.card)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using ((copyStep_tendsto I.card).mul_const (I.card : ℝ)).mul_const ((4 : ℝ) ^ I.card)
  refine free_spinCov_approx_right hm hf hg lam he hh (diffTest I F u) _ hr
    (fun n => ⟨_, _, _, (diffTest_bounds I F u hu n).1⟩)
    (fun n => (diffTest_bounds I F u hu n).2) (fun n => ?_)
  let t := copyStep I.card n
  let K (A : Finset ι) := t⁻¹ ^ I.card * (-1) ^ A.card
  let G (A : Finset ι) (φ : Field) := Real.exp (weakeningLog F (differenceWeakening u (I \ A) t) φ)
  have hD (φ : Field) : diffTest I F u n φ = ∑ A ∈ I.powerset, K A * G A φ :=
    product_expDifference_expansion I F u hu t φ
  have hl (A : Finset ι) : Tendsto (fun a : Site => K A *
      spinCov (freeState g lam) f (G A ∘ shiftField a)) cofinite (𝓝 0) := by
    have H := free_full_weakening_mixing hm hGG hf hg lam hM E F w (differenceWeakening u (I \ A) t)
      (fun e _ => differenceWeakening_mem_Icc I A u (copyStep_pos _ _).le (copyStep_card_le_one _ _) e)
    simpa only [mul_zero] using H.const_mul (K A)
  have hsum (a : Site) : spinCov (freeState g lam) f (diffTest I F u n ∘ shiftField a) =
      ∑ A ∈ I.powerset, K A * spinCov (freeState g lam) f (G A ∘ shiftField a) := by
    rw [show diffTest I F u n ∘ shiftField a =
      fun φ => ∑ A ∈ I.powerset, K A * G A (shiftField a φ) from
        funext fun φ => hD (shiftField a φ)]
    have hG (A : Finset ι) := (weakeningExp_envelope F (differenceWeakening u (I \ A) t)).shift a
    rw [covariance_finset_right _ I.powerset f (fun A φ => K A * G A (shiftField a φ)) (fun A _ => ((hG A).integrable hm hf hg lam).const_mul (K A))
      (fun A _ => (((he.mul (hG A)).integrable hm hf hg lam).const_mul (K A)).congr
        (ae_of_all _ fun φ => by dsimp only [Pi.mul_apply, Function.comp_apply]; ring))]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [spinCov_comm _ f, show (fun φ => K A * G A (shiftField a φ)) = K A • (G A ∘ shiftField a) from rfl,
      spinCov_smul, spinCov_comm _ (G A ∘ shiftField a)]
  simpa only [hsum, Finset.sum_const_zero] using
    (tendsto_finsetSum I.powerset (fun A _ => hl A))

end Phi44.Proofs.GPPSLimit
