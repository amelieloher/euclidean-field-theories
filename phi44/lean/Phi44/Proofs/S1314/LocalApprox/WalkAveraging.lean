module

public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.P1.Walk.Kernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
Average the weighted potential error in (e.compare) (paper lines 4481 and
4983). The integral estimate accounts for the time integral before applying
the uniform moment bound.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs.LocalApprox

private theorem walk_weights_le_one {s : ℝ} (hs : 0 ≤ s) (S : Finset Site) :
    ∑ y ∈ S, walkKernel s y ≤ 1 :=
  ((Walk.walkKernel_summable hs).sum_le_tsum S (fun y _ => Walk.walkKernel_nonneg hs y)).trans
    (Walk.walkKernel_tsum_le hs)

/-- Taking expectations of the weighted time integral in (e.compare) costs
at most the time horizon times the uniform (L^1) potential error. -/
public theorem averaged_walk_potential_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ} (ht : 0 ≤ t) (S : Finset Site)
    (F : ℝ → Ω → Site → ℝ)
    (hm : ∀ y, Measurable (fun p : ℝ × Ω => F p.1 p.2 y))
    (hc : ∀ ω y, Continuous (fun s => F s ω y)) {B : ℝ≥0∞}
    (hB : ∀ s ∈ Icc 0 t, ∀ y ∈ S, eLpNorm (fun ω => F s ω y) 1 P ≤ B) :
    eLpNorm (fun ω => ∫ s in (0 : ℝ)..t, ∑ y ∈ S, walkKernel s y * |F s ω y|) 1 P ≤
      ENNReal.ofReal t * B := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  let A (s : ℝ) (ω : Ω) := ∑ y ∈ S, walkKernel s y * |F s ω y|
  have hA : Measurable (fun p : ℝ × Ω => A p.1 p.2) :=
    Finset.measurable_fun_sum S fun y _ =>
      ((Walk.walkKernel_continuous y).measurable.comp measurable_fst).fun_mul
        (continuous_abs.measurable.comp (hm y))
  have hA₀ (s : ℝ) (hs : 0 ≤ s) (ω : Ω) : 0 ≤ A s ω :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Walk.walkKernel_nonneg hs y) (abs_nonneg _)
  let J (ω : Ω) := ∫ s, A s ω ∂ν
  have hJ : Measurable J := hA.stronglyMeasurable.integral_prod_left'.measurable
  have hJ_eq (ω : Ω) : ‖J ω‖ₑ = ∫⁻ s, ENNReal.ofReal (A s ω) ∂ν := by
    have hcA : Continuous (fun s => A s ω) := continuous_finsetSum S fun y _ =>
      (Walk.walkKernel_continuous y).mul (hc ω y).abs
    have hi : Integrable (fun s => A s ω) ν := (hcA.intervalIntegrable 0 t).1
    have hp : ∀ᵐ s ∂ν, 0 ≤ A s ω := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hA₀ s hs.1.le ω
    rw [Real.enorm_eq_ofReal (integral_nonneg_of_ae hp)]
    exact ofReal_integral_eq_lintegral_ofReal hi hp
  have hnorm (s : ℝ) (hs : s ∈ Ioc 0 t) :
      ∫⁻ ω, ENNReal.ofReal (A s ω) ∂P ≤ B := by
    have hf (y : Site) : Measurable (fun ω => F s ω y) :=
      (hm y).comp (measurable_const.prodMk measurable_id)
    have hsum (ω : Ω) : ENNReal.ofReal (A s ω) =
        ∑ y ∈ S, ENNReal.ofReal (walkKernel s y) * ‖F s ω y‖ₑ := by
      dsimp only [A]
      rw [ENNReal.ofReal_sum_of_nonneg (fun y _ =>
        mul_nonneg (Walk.walkKernel_nonneg hs.1.le y) (abs_nonneg _))]
      apply Finset.sum_congr rfl
      intro y _
      rw [ENNReal.ofReal_mul (Walk.walkKernel_nonneg hs.1.le y), Real.enorm_eq_ofReal_abs]
    simp_rw [hsum]
    rw [lintegral_finsetSum _ (fun y _ => (hf y).enorm.const_mul _)]
    calc
      _ = ∑ y ∈ S, ENNReal.ofReal (walkKernel s y) * eLpNorm (fun ω => F s ω y) 1 P := by
        apply Finset.sum_congr rfl
        intro y _
        rw [lintegral_const_mul _ (hf y).enorm, ← eLpNorm_one_eq_lintegral_enorm
          (hf y).aestronglyMeasurable]
      _ ≤ (∑ y ∈ S, ENNReal.ofReal (walkKernel s y)) * B := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun y hy => by gcongr; exact hB s ⟨hs.1.le, hs.2⟩ y hy
      _ ≤ B := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => Walk.walkKernel_nonneg hs.1.le y)]
        have hh : ENNReal.ofReal (∑ y ∈ S, walkKernel s y) ≤ 1 := by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (walk_weights_le_one hs.1.le S)
        exact (mul_le_mul_left hh B).trans_eq (one_mul B)
  simp_rw [intervalIntegral.integral_of_le ht]
  change eLpNorm J 1 P ≤ _
  rw [eLpNorm_one_eq_lintegral_enorm hJ.aestronglyMeasurable]
  simp_rw [hJ_eq]
  rw [lintegral_lintegral_swap (f := fun ω s => ENNReal.ofReal (A s ω))
    (hA.comp measurable_swap).ennreal_ofReal.aemeasurable]
  calc
    _ ≤ ∫⁻ s, B ∂ν := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hnorm s hs)
    _ = _ := by simp [ν, Real.volume_Ioc, mul_comm]

/-- A bounded walk-mass error remains small in (L^2) after taking the
conditional mean over independent drivers. -/
public theorem conditional_walk_error_L2 {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : X × W → ℝ) (hF : AEMeasurable F (μ.prod ν)) {D : ℝ} (hD : ∀ p, ‖F p‖ ≤ D) :
    eLpNorm (fun a => ∫ w, F (a, w) ∂ν) 2 μ ^ 2 ≤
      ENNReal.ofReal D * eLpNorm F 1 (μ.prod ν) := by
  let G (a : X) := ∫ w, F (a, w) ∂ν
  have hG : AEStronglyMeasurable G μ := hF.aestronglyMeasurable.integral_prod_right'
  have hc (a : X) : ‖G a‖ ≤ D := by
    simpa only [probReal_univ, mul_one] using (norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun w => F (a, w)) (ae_of_all _ fun w => hD (a, w)))
  have ht (a : X) : ‖G a‖ₑ ^ 2 ≤ ENNReal.ofReal D * ‖G a‖ₑ := by
    rw [pow_two]
    have h := ENNReal.ofReal_le_ofReal (hc a)
    rw [ofReal_norm] at h
    exact mul_le_mul_left h _
  have hLp : eLpNorm G 2 μ ^ 2 = ∫⁻ a, ‖G a‖ₑ ^ 2 ∂μ := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, NNReal.coe_natCast, Nat.cast_ofNat,
      ENNReal.rpow_ofNat] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hG)
  have hcond (a : X) : ‖G a‖ₑ ≤ ∫⁻ w, ‖F (a, w)‖ₑ ∂ν :=
    enorm_integral_le_lintegral_enorm _
  rw [hLp, eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable, lintegral_prod _ hF.enorm]
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal D * ‖G a‖ₑ ∂μ := lintegral_mono ht
    _ = ENNReal.ofReal D * ∫⁻ a, ‖G a‖ₑ ∂μ := lintegral_const_mul'' _ hG.enorm
    _ ≤ _ := mul_le_mul_right (lintegral_mono hcond) _

end Phi44.Proofs.LocalApprox
