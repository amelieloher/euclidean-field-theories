module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Averages of square integrable functions

Paper `paper/phi44eps.tex`, lines 3922–3934. The operator `K_u` is an average with the weights `w_y = K_u(x-y)`, `∑_y w_y = 1`. If the second moments of the functions `f_y` are at most `A`, then
`∑_y w_y f_y` converges absolutely almost surely and in the mean, and its second moment is at most `A` (`memLp_average`). If the conditional means of the `f_y` vanish, so does that of the
average (`condExp_average`).
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.ObsInnovation

variable {ι Ω : Type*} [Countable ι] {m : MeasurableSpace Ω} {P : Measure Ω} {w : ι → ℝ} {f : ι → Ω → ℝ} {A : ℝ}

/-- `∑ w_y f_y²` converges almost surely, and its mean is at most `A`. -/
private theorem average_sq (hw : ∀ y, 0 ≤ w y) (hw1 : HasSum w 1) (hf : ∀ y, Measurable (f y)) (hf2 : ∀ y, MemLp (f y) 2 P) (hA : ∀ y, ∫ ω, f y ω ^ 2 ∂P ≤ A) :
    (∀ᵐ ω ∂P, Summable fun y => w y * f y ω ^ 2) ∧ Integrable (fun ω => ∑' y, w y * f y ω ^ 2) P ∧ ∫ ω, ∑' y, w y * f y ω ^ 2 ∂P ≤ A := by
  have hi (y : ι) : Integrable (fun ω => w y * f y ω ^ 2) P := (hf2 y).integrable_sq.const_mul _
  have h0 (y : ι) (ω : Ω) : 0 ≤ w y * f y ω ^ 2 := mul_nonneg (hw y) (sq_nonneg _)
  have h1 (y : ι) : ∫⁻ ω, ENNReal.ofReal (w y * f y ω ^ 2) ∂P ≤ ENNReal.ofReal (w y * A) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi y) (.of_forall (h0 y)), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hA y) (hw y))
  have hm (y : ι) : Measurable fun ω => ENNReal.ofReal (w y * f y ω ^ 2) := (((hf y).pow_const 2).const_mul _).ennreal_ofReal
  have h2 : ∫⁻ ω, ∑' y, ENNReal.ofReal (w y * f y ω ^ 2) ∂P < ⊤ := by
    rw [lintegral_tsum fun y => (hm y).aemeasurable]
    exact (ENNReal.tsum_le_tsum h1).trans_lt (hw1.summable.mul_right A).tsum_ofReal_lt_top
  have h3 : ∀ᵐ ω ∂P, Summable fun y => w y * f y ω ^ 2 := by
    filter_upwards [ae_lt_top (Measurable.tsum hm) h2.ne] with ω hω
    have h4 := ENNReal.summable_toReal hω.ne
    simpa only [ENNReal.toReal_ofReal (h0 _ ω)] using h4
  have hS : Measurable fun ω => ∑' y, w y * f y ω ^ 2 := Measurable.tsum fun y => ((hf y).pow_const 2).const_mul _
  have h5 : Integrable (fun ω => ∑' y, w y * f y ω ^ 2) P := by
    refine ⟨hS.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun ω => tsum_nonneg fun y => h0 y ω)).2 ?_⟩
    refine (lintegral_congr_ae ?_).trans_lt h2
    filter_upwards [h3] with ω hω
    exact ENNReal.ofReal_tsum_of_nonneg (fun y => h0 y ω) hω
  refine ⟨h3, h5, ?_⟩
  have hn (y : ι) : ∫ ω, ‖w y * f y ω ^ 2‖ ∂P = w y * ∫ ω, f y ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => Real.norm_of_nonneg (h0 y ω))
  have hsum : Summable fun y => w y * ∫ ω, f y ω ^ 2 ∂P :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg (hw y) (integral_nonneg fun _ => sq_nonneg _)) (fun y => mul_le_mul_of_nonneg_left (hA y) (hw y)) (hw1.summable.mul_right A)
  have h6 := hasSum_integral_of_summable_integral_norm hi (by simpa only [hn] using hsum)
  rw [← h6.tsum_eq]
  simp only [integral_const_mul]
  refine (hsum.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (hA y) (hw y)) (hw1.summable.mul_right A)).trans_eq ?_
  rw [tsum_mul_right, hw1.tsum_eq, one_mul]

omit [Countable ι] in
/-- The series and the inequality of Cauchy and Schwarz at one point. -/
private theorem average_at (hw : ∀ y, 0 ≤ w y) (hw1 : HasSum w 1) {a : ι → ℝ} (h : Summable fun y => w y * a y ^ 2) :
    (Summable fun y => w y * a y) ∧ (∑' y, w y * a y) ^ 2 ≤ ∑' y, w y * a y ^ 2 := by
  have h1 : Summable fun y => w y * a y := by
    refine Summable.of_norm_bounded (hw1.summable.add h) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw y), ← sq_abs (a y)]
    nlinarith [hw y, mul_nonneg (hw y) (sq_nonneg (|a y| - 1)), mul_nonneg (hw y) (abs_nonneg (a y))]
  refine ⟨h1, ?_⟩
  set S := ∑' y, w y * a y with hS
  have h2 : HasSum (fun y => w y * (a y - S) ^ 2) (∑' y, w y * a y ^ 2 - 2 * S * S + S ^ 2 * 1) :=
    ((h.hasSum.sub (h1.hasSum.mul_left (2 * S))).add (hw1.mul_left (S ^ 2))).congr_fun fun y => by ring
  have h3 := h2.nonneg fun y => mul_nonneg (hw y) (sq_nonneg _)
  linarith

/-- **The second moment of an average.** -/
theorem memLp_average (hw : ∀ y, 0 ≤ w y) (hw1 : HasSum w 1) (hf : ∀ y, Measurable (f y)) (hf2 : ∀ y, MemLp (f y) 2 P) (hA : ∀ y, ∫ ω, f y ω ^ 2 ∂P ≤ A) :
    (∀ᵐ ω ∂P, Summable fun y => w y * f y ω) ∧ MemLp (fun ω => ∑' y, w y * f y ω) 2 P ∧ ∫ ω, (∑' y, w y * f y ω) ^ 2 ∂P ≤ A := by
  obtain ⟨h1, h2, h3⟩ := average_sq hw hw1 hf hf2 hA
  have hS : Measurable fun ω => ∑' y, w y * f y ω := Measurable.tsum fun y => (hf y).const_mul _
  have h4 : ∀ᵐ ω ∂P, (∑' y, w y * f y ω) ^ 2 ≤ ∑' y, w y * f y ω ^ 2 := h1.mono fun ω hω => (average_at hw hw1 hω).2
  have h5 : Integrable (fun ω => (∑' y, w y * f y ω) ^ 2) P :=
    h2.mono' (hS.pow_const 2).aestronglyMeasurable (h4.mono fun ω hω => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨h1.mono fun ω hω => (average_at hw hw1 hω).1, (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).2 h5, (integral_mono_ae h5 h2 h4).trans h3⟩

/-- Averages of functions with bounded first moments: the first moment. -/
theorem lintegral_average_le (hw : ∀ y, 0 ≤ w y) (hw1 : HasSum w 1) (hf : ∀ y, Measurable (f y)) {B : ENNReal} (hB : ∀ y, ∫⁻ ω, ‖f y ω‖ₑ ∂P ≤ B) :
    ∫⁻ ω, ∑' y, ‖w y * f y ω‖ₑ ∂P ≤ B := by
  rw [lintegral_tsum fun y => ((hf y).const_mul _).enorm.aemeasurable]
  simp only [enorm_mul]
  calc ∑' y, ∫⁻ ω, ‖w y‖ₑ * ‖f y ω‖ₑ ∂P ≤ ∑' y, ‖w y‖ₑ * B := ENNReal.tsum_le_tsum fun y => by
        rw [lintegral_const_mul _ (hf y).enorm]
        exact mul_le_mul_right (hB y) _
    _ = B := by
        rw [ENNReal.tsum_mul_right]
        have h : ∑' y, ‖w y‖ₑ = 1 := by
          simp only [Real.enorm_of_nonneg (hw _)]
          rw [← ENNReal.ofReal_tsum_of_nonneg hw hw1.summable, hw1.tsum_eq, ENNReal.ofReal_one]
        rw [h, one_mul]

/-- The sum of a series that converges absolutely in the mean is integrable. -/
theorem integrable_tsum_of_summable (hf : ∀ y, Measurable (f y)) (hi : ∀ y, Integrable (f y) P) (hs : Summable fun y => ∫ ω, ‖f y ω‖ ∂P) : Integrable (fun ω => ∑' y, f y ω) P := by
  refine ⟨(Measurable.tsum hf).aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ ω, ∑' y, ‖f y ω‖ₑ ∂P < ⊤ := by
    rw [lintegral_tsum fun y => (hf y).enorm.aemeasurable]
    simp only [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    exact hs.tsum_ofReal_lt_top
  exact (lintegral_mono fun ω => enorm_tsum_le_tsum_enorm).trans_lt h1

/-- **The conditional mean of an average** of functions whose conditional means vanish. -/
theorem condExp_average [IsProbabilityMeasure P] (hw : ∀ y, 0 ≤ w y) (hw1 : HasSum w 1) (hf : ∀ y, Measurable (f y))
    (hf2 : ∀ y, MemLp (f y) 2 P) (hA : ∀ y, ∫ ω, f y ω ^ 2 ∂P ≤ A) {m₁ : MeasurableSpace Ω} (h₁ : m₁ ≤ m) (h : ∀ y, P[f y | m₁] =ᵐ[P] 0) : P[fun ω => ∑' y, w y * f y ω | m₁] =ᵐ[P] 0 := by
  have hi (y : ι) : Integrable (f y) P := (hf2 y).integrable one_le_two
  have hS := (memLp_average hw hw1 hf hf2 hA).2.1.integrable one_le_two
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq h₁ hS (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero
  have h2 (y : ι) : ∫ ω, ‖f y ω‖ ∂P ≤ 1 + A := by
    have h3 : ∫ ω, ‖f y ω‖ ∂P ≤ ∫ ω, (1 + f y ω ^ 2) ∂P := by
      refine integral_mono (hi y).norm ((integrable_const 1).add (hf2 y).integrable_sq) fun ω => ?_
      change |f y ω| ≤ 1 + f y ω ^ 2
      nlinarith [sq_nonneg (|f y ω| - 1), sq_abs (f y ω), abs_nonneg (f y ω)]
    rw [integral_add (integrable_const 1) (hf2 y).integrable_sq, integral_const, probReal_univ, one_smul] at h3
    exact h3.trans (add_le_add le_rfl (hA y))
  have h4 : Summable fun y => ∫ ω in s, ‖w y * f y ω‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun y => integral_nonneg fun _ => norm_nonneg _) (fun y => ?_) (hw1.summable.mul_right (1 + A))
    refine (setIntegral_le_integral ((hi y).const_mul _).norm (.of_forall fun _ => norm_nonneg _)).trans ?_
    simp only [norm_mul, Real.norm_of_nonneg (hw y)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h2 y) (hw y)
  have h5 := (hasSum_integral_of_summable_integral_norm (fun y => ((hi y).const_mul (w y)).integrableOn (s := s)) h4).tsum_eq
  rw [← h5]
  have h6 (y : ι) : ∫ ω in s, w y * f y ω ∂P = 0 := by
    rw [integral_const_mul, ← setIntegral_condExp h₁ (hi y) hs, integral_congr_ae (ae_restrict_of_ae (h y))]
    simp
  simp [h6]

end Phi44Eps.Proofs.ObsInnovation
