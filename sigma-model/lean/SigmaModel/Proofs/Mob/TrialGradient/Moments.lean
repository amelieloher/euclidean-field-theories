module

public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Proofs.Cost.TraceLow.Conditional
public import Mathlib.Algebra.Order.Chebyshev

/-! Finite average and directional chord moment bounds for L5533–L5539. -/

public section

open MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace SigmaModel.MobTrialGradientProof

noncomputable section

@[expose] def average {I E : Type*} [Fintype I] [AddCommMonoid E] [SMul ℝ E]
    (u : I → E) : E :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, u i

theorem average_moment {Ω I E : Type} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0}
    (hp : 1 ≤ p) (u : I → Ω → E) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i, SpinLpLe μ p (u i) C) :
    SpinLpLe μ p (fun q => average fun i => u i q) C := by
  have h := (SpinLpLe.sum hp Finset.univ u (fun _ => C) (fun i _ => hu i)
    (fun _ _ => hC)).smul (Fintype.card I : ℝ)⁻¹
  convert h using 1
  · funext q
    simp [average, Finset.sum_apply]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹), ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (Fintype.card I : ℝ) ≠ 0), one_mul]

theorem average_chord_sq {I E : Type} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : I → E) (v : E) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ‖v‖ = 1) :
    (average fun i => ‖u i - v‖)^2 ≤ 2 * ‖average u - v‖ := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by dsimp [N]; positivity
  have hsum (i : I) : ‖u i - v‖^2 ≤ 2 - 2 * inner ℝ (u i) v := by
    rw [norm_sub_sq_real, hv]
    nlinarith [hu i, norm_nonneg (u i)]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖u i-v‖)
  have hmean : N⁻¹ * (∑ i, inner ℝ (u i) v) = inner ℝ (average u) v := by
    rw [average, real_inner_smul_left, sum_inner]
  have hbound : N⁻¹ * ∑ i, ‖u i-v‖^2 ≤ 2 * ‖average u - v‖ := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsum i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hN.le)
    change (N⁻¹ * ∑ i, ‖u i-v‖^2) ≤ N⁻¹ * (N*2-2*∑ i, inner ℝ (u i) v) at hh'
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul,
      mul_left_comm, hmean] at hh'
    have hinner := abs_real_inner_le_norm (v - average u) v
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hv, mul_one, norm_sub_rev] at hinner
    linarith [le_abs_self (1^2 - inner ℝ (average u) v)]
  have hcs' : (N⁻¹ * ∑ i, ‖u i-v‖)^2 ≤ N⁻¹ * ∑ i, ‖u i-v‖^2 := by
    rw [mul_pow]
    simp only [Finset.card_univ] at hcs
    change (∑ i, ‖u i-v‖)^2 ≤ N * ∑ i, ‖u i-v‖^2 at hcs
    calc
      _ ≤ N⁻¹^2 * (N * ∑ i, ‖u i-v‖^2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by field_simp
  exact hcs'.trans hbound

theorem average_chord_moment {Ω I E : Type} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ≥0}
    (u : I → Ω → E) (v : Ω → E) (hu : ∀ i, StronglyMeasurable (u i))
    (hv : StronglyMeasurable v) (hnorm : ∀ i q, ‖u i q‖ ≤ 1)
    (hunit : ∀ᵐ q ∂μ, ‖v q‖ = 1) {C : ℝ} (hC : 0 ≤ C)
    (havg : SpinLpLe μ p (fun q => average (fun i => u i q) - v q) C) :
    SpinLpLe μ p (fun q => average fun i => ‖u i q - v q‖) (Real.sqrt (2*C)) := by
  let f (q : Ω) := average fun i => ‖u i q - v q‖
  have hf : StronglyMeasurable f := by
    unfold f average
    have h := (Finset.stronglyMeasurable_sum (s := Finset.univ)
      (fun i _ => ((hu i).sub hv).norm)).const_smul ((Fintype.card I : ℝ)⁻¹)
    convert h using 1
    funext q
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply]
  have hpoint : ∀ᵐ q ∂μ, f q ^ 2 ≤ 2 * ‖average (fun i => u i q) - v q‖ := by
    filter_upwards [hunit] with q hq
    exact average_chord_sq _ _ (fun i => hnorm i q) hq
  refine ⟨hf, ?_⟩
  have hsq : eLpNorm (fun q => f q ^ 2) ((p : ℝ≥0∞)/2) μ =
      eLpNorm f (p : ℝ≥0∞) μ ^ 2 := by
    have he := eLpNorm_norm_rpow (μ := μ) (p := (p : ℝ≥0∞)/2) f
      hf.aestronglyMeasurable (show (0:ℝ) < 2 by norm_num)
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ENNReal.rpow_two,
      ENNReal.ofReal_ofNat] at he
    rwa [ENNReal.div_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)] at he
  have hscaled := havg.norm.smul 2
  have hscaled' : eLpNorm (fun q => 2 * ‖average (fun i => u i q) - v q‖)
      ((p : ℝ≥0∞)/2) μ ≤ ENNReal.ofReal (2*C) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le (q := (p : ℝ≥0∞)) (by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_right' (by norm_num : (2:ℝ≥0∞)⁻¹ ≤ 1))).trans ?_
    have he : (fun q => 2 * ‖average (fun i => u i q) - v q‖) =
        (2 : ℝ) • (fun q => ‖average (fun i => u i q) - v q‖) := by
      funext q
      simp [Pi.smul_apply, smul_eq_mul]
    rw [he]
    simpa only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using hscaled.2
  have hle : eLpNorm (fun q => f q ^ 2) ((p : ℝ≥0∞)/2) μ ≤
      ENNReal.ofReal (2*C) := by
    apply (eLpNorm_mono_ae ((hf.pow 2).aestronglyMeasurable) ?_).trans hscaled'
    filter_upwards [hpoint] with q hq
    change ‖f q ^ 2‖ ≤ ‖2 * ‖average (fun i => u i q) - v q‖‖
    simpa only [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖average (fun i => u i q) - v q‖)] using hq
  rw [hsq] at hle
  apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2:ℕ) ≠ 0)).mp
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  exact hle

end

end SigmaModel.MobTrialGradientProof
