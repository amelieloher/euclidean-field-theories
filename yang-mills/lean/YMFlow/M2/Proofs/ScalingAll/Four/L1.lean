module

public import YMFlow.M2.Proofs.ScalingAll.Four.Unique
import YMFlow.Lib.Haar.Haar03
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus01

/-!
# Fourier series of absolutely summable fields: inversion, Parseval, convolution

`tsum_link`, `summable_dir`, `shiftEquiv`, `l1_block`, `l1_conv` are copied from M1 `F2_1` (namespace
changed); inversion and Parseval are proved directly (orthogonality and Fubini).
-/

public section

noncomputable section

open MeasureTheory Complex

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-! ## Integrals of absolutely convergent series of waves -/

theorem integrableOn_kbox_of_bound {g : (Dir → ℝ) → ℂ} (hg : AEStronglyMeasurable g μk) {M : ℝ}
    (hM : ∀ q, ‖g q‖ ≤ M) : IntegrableOn g kbox := by
  have hfin : volume kbox < ⊤ := by
    rw [kbox, Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure μk := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  exact Integrable.of_bound (C := M) hg (Filter.Eventually.of_forall hM)

/-- Fubini for a summable family of bounded measurable functions times an integrable function. -/
theorem integral_tsum_mul {c : Pt ℤ → ℂ} (hc : Summable fun y => ‖c y‖)
    (w : Pt ℤ → (Dir → ℝ) → ℂ) (hw : ∀ y, Continuous (w y)) (hw1 : ∀ y q, ‖w y q‖ ≤ 1)
    {g : (Dir → ℝ) → ℂ} (hg : IntegrableOn g kbox) :
    ∫ q in kbox, (∑' y, c y * w y q) * g q = ∑' y, c y * ∫ q in kbox, w y q * g q := by
  have hint : ∀ y, Integrable (fun q => c y * w y q * g q) μk := fun y =>
    (hg.bdd_mul ((hw y).aestronglyMeasurable.const_mul (c y))
      (Filter.Eventually.of_forall fun q => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hw1 y q)))
  have hnorm : ∀ y, ∫ q, ‖c y * w y q * g q‖ ∂μk ≤ ‖c y‖ * ∫ q, ‖g q‖ ∂μk := by
    intro y
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => norm_nonneg _)
      (hg.norm.const_mul _) (Filter.Eventually.of_forall fun q => ?_)
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hw1 y q))
      (norm_nonneg _)
  have hs : Summable fun y => ∫ q, ‖c y * w y q * g q‖ ∂μk :=
    Summable.of_nonneg_of_le (fun y => integral_nonneg fun q => norm_nonneg _) hnorm
      (hc.mul_right _)
  have h := hasSum_integral_of_summable_integral_norm hint hs
  calc ∫ q in kbox, (∑' y, c y * w y q) * g q = ∫ q, ∑' y, c y * w y q * g q ∂μk :=
        integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; rw [tsum_mul_right])
    _ = ∑' y, ∫ q, c y * w y q * g q ∂μk := h.tsum_eq.symm
    _ = _ := tsum_congr fun y => by rw [← integral_const_mul]; simp only [mul_assoc]

theorem integrableOn_fourierField (u : Field ℤ ℝ) (hu : Summable fun e => |u e|) (i : Dir) :
    IntegrableOn (fun q => fourierField u q i) kbox :=
  integrableOn_kbox_of_bound (Lib.Haar.continuous_fourierField u hu i).aestronglyMeasurable
    (Lib.Haar.norm_fourierField_le u hu · i)

/-- Coefficient of a wave: `∫ e^{ik·x} e^{-ik·y} = (2π)⁴ δ_{xy}`. -/
theorem integral_wave_mul_star (x y : Pt ℤ) :
    ∫ q in kbox, ewave q x * star (ewave q y) = if x = y then (((2 * Real.pi) ^ 4 : ℝ) : ℂ) else 0 := by
  have : ∀ q, ewave q x * star (ewave q y) = ewave q (x - y) := fun q => by
    rw [Lib.SUChart.star_ewave, ← ewave_add, sub_eq_add_neg]
  simp_rw [this, Lib.SUChart.integral_wave_box, sub_eq_zero]

/-- **Inversion** for absolutely summable fields: `u(x,i) = (2π)⁻⁴ ∫ û_i(q) e^{iq·x} dq`. -/
theorem l1_inv (u : Field ℤ ℝ) (hu : Summable fun e => |u e|) (x : Pt ℤ) (i : Dir) :
    ∫ q in kbox, ewave q x * fourierField u q i = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * u (x, i) := by
  have hc : Summable fun y : Pt ℤ => ‖(u (y, i) : ℂ)‖ := by simpa using Lib.Series.summable_dir hu i
  have h := integral_tsum_mul hc (fun y q => star (ewave q y)) (fun y => (continuous_ewave y).star)
    (fun y q => by simp [norm_ewave]) (g := fun q => ewave q x)
    (integrableOn_kbox_of_bound (continuous_ewave x).aestronglyMeasurable (fun q => (norm_ewave q x).le))
  have e1 : ∫ q in kbox, ewave q x * fourierField u q i =
      ∫ q in kbox, (∑' y, (u (y, i) : ℂ) * star (ewave q y)) * ewave q x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [fourierField]; ring
  rw [e1, h]
  rw [tsum_eq_single x]
  · rw [show (∫ q in kbox, star (ewave q x) * ewave q x) = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) by
      simp_rw [mul_comm (star _)]; rw [integral_wave_mul_star, if_pos rfl]]
    ring
  · intro y hy
    simp_rw [mul_comm (star (ewave _ y))]
    rw [integral_wave_mul_star, if_neg (Ne.symm hy), mul_zero]

/-- **Parseval** for absolutely summable fields. -/
theorem l1_parseval (u v : Field ℤ ℝ) (hu : Summable fun e => |u e|) (hv : Summable fun e => |v e|) :
    ((∑' e, u e * v e : ℝ) : ℂ) = (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ *
      ∫ q in kbox, star (fourierField u q) ⬝ᵥ fourierField v q := by
  have hπ : (((2 * Real.pi) ^ 4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 4).ne'
  have huv : Summable fun e => u e * v e := by
    refine Summable.of_norm_bounded (hu.mul_right (∑' e, |v e|)) fun e => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hv.le_tsum e fun _ _ => abs_nonneg _) (abs_nonneg _)
  have hstar : ∀ q i, star (fourierField u q i) = ∑' y, (u (y, i) : ℂ) * ewave q y := by
    intro q i
    unfold fourierField
    rw [tsum_star]
    refine tsum_congr fun y => ?_
    simp
  have hdot : ∀ q, star (fourierField u q) ⬝ᵥ fourierField v q =
      ∑ i, (∑' y, (u (y, i) : ℂ) * ewave q y) * fourierField v q i := by
    intro q; simp only [dotProduct, Pi.star_apply, hstar]
  simp_rw [hdot]
  rw [integral_finsetSum _ fun i _ => ?_]
  · have hc : ∀ i, Summable fun y : Pt ℤ => ‖(u (y, i) : ℂ)‖ := fun i => by
      simpa using Lib.Series.summable_dir hu i
    simp_rw [integral_tsum_mul (hc _) (fun y q => ewave q y) continuous_ewave
      (fun y q => (norm_ewave q y).le) (integrableOn_fourierField v hv _), l1_inv v hv]
    rw [Lib.Series.tsum_link _ huv, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    push_cast
    field_simp
  · have hc : Summable fun y : Pt ℤ => ‖(u (y, i) : ℂ)‖ := by simpa using Lib.Series.summable_dir hu i
    refine integrableOn_kbox_of_bound (M := (∑' y, ‖(u (y, i) : ℂ)‖) * ∑' e, |v e|) ?_ fun q => ?_
    · exact ((continuous_tsum (u := fun y => ‖(u (y, i) : ℂ)‖) (fun y => continuous_const.mul
        (continuous_ewave y)) hc (fun y q => by simp [norm_ewave])).mul
        (Lib.Haar.continuous_fourierField v hv i)).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul ?_ (Lib.Haar.norm_fourierField_le v hv q i) (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
      refine (norm_tsum_le_tsum_norm (by simpa [norm_ewave] using hc)).trans (le_of_eq ?_)
      exact tsum_congr fun y => by simp [norm_ewave]

end YMFlow.M2.Proofs.ScalingAll
