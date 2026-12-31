module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Group.Convolution
public import YMFlow.Lib.Misc.Misc01

/-!
# OnEvent: two Gaussian laws with close covariances (09:322-334)

For a family of functions with a Lipschitz bound of the whole family, the expectations under two centred Gaussian
laws whose covariances differ by at most `δ` in every entry are close: `S₁ + nδ = S₂ + (S₁ + nδ - S₂)`, and both
added matrices are positive semidefinite, so that each law is compared with its convolution with a small one.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset ProbabilityTheory Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mvG_add {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    multivariateGaussian 0 (S + T) = (multivariateGaussian 0 S).conv (multivariateGaussian 0 T) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_multivariateGaussian (hS.add hT), charFun_multivariateGaussian hS,
    charFun_multivariateGaussian hT, ← Complex.exp_add]
  congr 1
  rw [Matrix.add_mulVec, dotProduct_add]
  push_cast
  simp
  ring

/-- The first absolute moment of the standard normal law. -/
def gm : ℝ := ∫ y, |y| ∂(gaussianReal 0 1)

theorem gm_nonneg : 0 ≤ gm := integral_nonneg fun _ => abs_nonneg _

theorem lint_coord {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    ∫⁻ x, ‖x i‖ₑ ∂(multivariateGaussian 0 S) = ENNReal.ofReal (Real.sqrt (S i i) * gm) := by
  have h := YMFlow.Lib.Misc.abs_moment (0 : EuclideanSpace ℝ ι) hS i 1 one_pos
  simp only [PiLp.zero_apply, sub_zero, Real.rpow_one] at h
  have hi : Integrable (fun x : EuclideanSpace ℝ ι => x i) (multivariateGaussian 0 S) :=
    (IsGaussian.memLp_id (multivariateGaussian 0 S) 1 (by simp)).integrable le_rfl |>.eval_piLp i
  rw [Real.sqrt_eq_rpow, gm, ← h, ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]
  exact lintegral_congr fun x => Real.enorm_eq_ofReal_abs _

variable {κ : Type} [Countable κ] {h : κ → EuclideanSpace ℝ ι → ℝ} {M : ℝ}

/-- Adding an independent noise. -/
theorem noise_le (hM : 0 ≤ M) (hc : ∀ p, Continuous (h p)) (hb : ∀ p, ∃ B, ∀ x, |h p x| ≤ B)
    (hl : ∀ x y, ∑' p, ‖h p (x + y) - h p x‖ₑ ≤ ENNReal.ofReal M * ∑ i, ‖y i‖ₑ)
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    ∑' p, ‖∫ x, h p x ∂(multivariateGaussian 0 (S + T)) - ∫ x, h p x ∂(multivariateGaussian 0 S)‖ₑ ≤
      ENNReal.ofReal (M * ∑ i, Real.sqrt (T i i) * gm) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) T
  have hint : ∀ p (ρ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ρ], Integrable (h p) ρ := fun p ρ _ => by
    obtain ⟨B, hB⟩ := hb p
    exact Integrable.of_bound (hc p).aestronglyMeasurable B (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hB x)
  have h1 : ∀ p, ‖∫ x, h p x ∂(multivariateGaussian 0 (S + T)) - ∫ x, h p x ∂μ‖ₑ ≤
      ∫⁻ x, ∫⁻ y, ‖h p (x + y) - h p x‖ₑ ∂ν ∂μ := fun p => by
    have e : ∫ x, h p x ∂(multivariateGaussian 0 (S + T)) = ∫ x, ∫ y, h p (x + y) ∂ν ∂μ := by
      rw [mvG_add hS hT, integral_conv]
      rw [← mvG_add hS hT]
      exact hint p _
    have hj : Integrable (fun x => ∫ y, h p (x + y) ∂ν) μ := by
      have hi : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => h p (z.1 + z.2)) (μ.prod ν) := by
        obtain ⟨B, hB⟩ := hb p
        exact Integrable.of_bound ((hc p).comp (continuous_fst.add continuous_snd)).aestronglyMeasurable B
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB _)
      exact hi.integral_prod_left
    rw [e, ← integral_sub hj (hint p μ)]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
    have e2 : ∫ y, h p (x + y) ∂ν - h p x = ∫ y, (h p (x + y) - h p x) ∂ν := by
      obtain ⟨B, hB⟩ := hb p
      have hi : Integrable (fun y => h p (x + y)) ν :=
        Integrable.of_bound ((hc p).comp (continuous_const.add continuous_id)).aestronglyMeasurable B
          (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hB _)
      rw [integral_sub hi (integrable_const _)]
      simp
    simp only [e2]
    exact enorm_integral_le_lintegral_enorm _
  have hm : ∀ p, Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => ‖h p (z.1 + z.2) - h p z.1‖ₑ :=
    fun p => (((hc p).comp (continuous_fst.add continuous_snd)).sub ((hc p).comp continuous_fst)).measurable.enorm
  calc _ ≤ ∑' p, ∫⁻ x, ∫⁻ y, ‖h p (x + y) - h p x‖ₑ ∂ν ∂μ := ENNReal.tsum_le_tsum h1
    _ = ∫⁻ x, ∫⁻ y, ∑' p, ‖h p (x + y) - h p x‖ₑ ∂ν ∂μ := by
        rw [← lintegral_tsum fun p => (hm p).lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun x => ?_
        have h2 : ∀ p, Measurable fun y => ‖h p (x + y) - h p x‖ₑ := fun p =>
          ((hc p).comp (continuous_const.add continuous_id) |>.sub continuous_const).measurable.enorm
        exact (lintegral_tsum fun p => (h2 p).aemeasurable).symm
    _ ≤ ∫⁻ _, ∫⁻ y, ENNReal.ofReal M * ∑ i, ‖y i‖ₑ ∂ν ∂μ :=
        lintegral_mono fun x => lintegral_mono fun y => hl x y
    _ = _ := by
        have hmi : ∀ i, Measurable fun y : EuclideanSpace ℝ ι => ‖y i‖ₑ := fun i =>
          (by fun_prop : Continuous fun y : EuclideanSpace ℝ ι => y i).measurable.enorm
        rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmi i),
          lintegral_finsetSum _ fun i _ => hmi i, ENNReal.ofReal_mul hM,
          ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) gm_nonneg]
        simp only [ν, lint_coord hT]

/-- `S₁ + nδ - S₂ ≥ 0`. -/
theorem psd_shift {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) {δ : ℝ}
    (hd : ∀ i j, |S i j - T i j| ≤ δ) :
    (S + (Fintype.card ι * δ) • (1 : Matrix ι ι ℝ) - T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine (hS.1.add ?_).sub hT.1
    exact IsHermitian.ext fun i j => by simp [Matrix.one_apply, eq_comm]
  · have e : star x ⬝ᵥ (S + (Fintype.card ι * δ) • (1 : Matrix ι ι ℝ) - T) *ᵥ x =
        Fintype.card ι * δ * ∑ i, x i ^ 2 + ∑ i, ∑ j, (S i j - T i j) * (x i * x j) := by
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [star_trivial, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec,
        Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul]
      have e1 : ∀ (A : Matrix ι ι ℝ), ∑ i, ∑ j, x i * (A i j * x j) = ∑ i, ∑ j, A i j * (x i * x j) := fun A =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ i, x i * (Fintype.card ι * δ * x i) = ∑ i, Fintype.card ι * δ * x i ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e1, e2]; ring
    rw [e]
    have h1 : |∑ i, ∑ j, (S i j - T i j) * (x i * x j)| ≤ ∑ i, ∑ j, δ * ((x i ^ 2 + x j ^ 2) / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [abs_mul]
      refine mul_le_mul (hd i j) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hd i j))
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
    have h2 : ∑ i, ∑ j, δ * ((x i ^ 2 + x j ^ 2) / 2) = Fintype.card ι * δ * ∑ i, x i ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    rw [h2] at h1
    linarith [(abs_le.1 h1).1]

/-- **Two close Gaussian laws.** -/
theorem gauss_cmp (hM : 0 ≤ M) (hc : ∀ p, Continuous (h p)) (hb : ∀ p, ∃ B, ∀ x, |h p x| ≤ B)
    (hl : ∀ x y, ∑' p, ‖h p (x + y) - h p x‖ₑ ≤ ENNReal.ofReal M * ∑ i, ‖y i‖ₑ)
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i j, |S i j - T i j| ≤ δ) :
    ∑' p, ‖∫ x, h p x ∂(multivariateGaussian 0 S) - ∫ x, h p x ∂(multivariateGaussian 0 T)‖ₑ ≤
      ENNReal.ofReal (2 * (M * (Fintype.card ι * (Real.sqrt ((Fintype.card ι + 1) * δ) * gm)))) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hI : ((n * δ) • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (mul_nonneg hn hδ)
  have hD := psd_shift hS hT hd
  have h1 := noise_le hM hc hb hl hS hI
  have h2 := noise_le hM hc hb hl hT hD
  have e : T + (S + (n * δ) • (1 : Matrix ι ι ℝ) - T) = S + (n * δ) • (1 : Matrix ι ι ℝ) := by abel
  rw [e] at h2
  have hR : 0 ≤ M * (n * (Real.sqrt ((n + 1) * δ) * gm)) := by have := gm_nonneg; positivity
  have b : ∀ D : Matrix ι ι ℝ, (∀ i, D i i ≤ (n + 1) * δ) → ENNReal.ofReal (M * ∑ i, Real.sqrt (D i i) * gm) ≤
      ENNReal.ofReal (M * (n * (Real.sqrt ((n + 1) * δ) * gm))) := fun D hDi => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM)
    refine (Finset.sum_le_card_nsmul _ _ (Real.sqrt ((n + 1) * δ) * gm) fun i _ =>
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hDi i)) gm_nonneg).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
  have b1 := h1.trans (b _ fun i => by simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]; nlinarith)
  have b2 := h2.trans (b _ fun i => by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    nlinarith [(abs_le.1 (hd i i)).2])
  calc _ ≤ ∑' p, (‖∫ x, h p x ∂(multivariateGaussian 0 (S + (n * δ) • (1 : Matrix ι ι ℝ))) -
          ∫ x, h p x ∂(multivariateGaussian 0 S)‖ₑ +
        ‖∫ x, h p x ∂(multivariateGaussian 0 (S + (n * δ) • (1 : Matrix ι ι ℝ))) -
          ∫ x, h p x ∂(multivariateGaussian 0 T)‖ₑ) := ENNReal.tsum_le_tsum fun p => by
        rw [enorm_sub_rev (∫ x, h p x ∂(multivariateGaussian 0 (S + (n * δ) • (1 : Matrix ι ι ℝ))))
          (∫ x, h p x ∂(multivariateGaussian 0 S))]
        refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
        congr 1; ring
    _ ≤ _ := by
        rw [ENNReal.tsum_add, two_mul, ENNReal.ofReal_add hR hR]
        exact add_le_add b1 b2

end YMFlow.M2.Proofs.OnEvent
