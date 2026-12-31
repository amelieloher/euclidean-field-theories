module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Weighted estimate for a differentiated kernel (L3280–L3282)

Jensen uses the integral of the absolute kernel in the input variable.
Fubini then uses the corresponding bound in the output variable.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.Bg.ZonalWeighted

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weightedJensen (μ : Measure X) [IsFiniteMeasure μ]
    (k : X → ℝ) (hk : Measurable k) (B : ℝ) (hB : ∀ x, |k x| ≤ B)
    (F : X → E) (hF : StronglyMeasurable F) (L : ℝ) (hL : ∀ x, ‖F x‖ ≤ L)
    {p D : ℝ} (hp : 1 ≤ p) (hrow : (∫ x, |k x| ∂μ) ≤ D) :
    ‖∫ x, k x • F x ∂μ‖ ^ p ≤ D ^ (p - 1) * ∫ x, |k x| * ‖F x‖ ^ p ∂μ := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal |k x|)
  have hka : Measurable (fun x => |k x|) := continuous_abs.measurable.comp hk
  have hk' : Measurable (fun x => ENNReal.ofReal |k x|) := hka.ennreal_ofReal
  have hki : Integrable (fun x => |k x|) μ :=
    Integrable.of_bound hka.aestronglyMeasurable B
      (.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)
  have hν : ν univ = ENNReal.ofReal (∫ x, |k x| ∂μ) := by
    change (μ.withDensity (fun x => ENNReal.ofReal |k x|)) univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hki (.of_forall fun x => abs_nonneg _)]
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.ofReal_lt_top⟩
  have hm : ν.real univ = ∫ x, |k x| ∂μ := by
    rw [measureReal_def, hν, ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _)]
  have hi (a : X → ℝ) : (∫ x, a x ∂ν) = ∫ x, |k x| * a x ∂μ := by
    change (∫ x, a x ∂(μ.withDensity fun x => ENNReal.ofReal |k x|)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hk' (by simp)]
    simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  have hn : ‖∫ x, k x • F x ∂μ‖ ≤ ∫ x, ‖F x‖ ∂ν := by
    rw [hi]
    simpa only [norm_smul, Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ) (f := fun x => k x • F x))
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hν0 : ν = 0
  · have hn0 : ‖∫ x, k x • F x ∂μ‖ = 0 := by
      rw [hν0, integral_zero_measure] at hn
      exact le_antisymm hn (norm_nonneg _)
    rw [hn0, Real.zero_rpow hp0.ne', ← hi, hν0, integral_zero_measure, mul_zero]
  · have : NeZero ν := ⟨hν0⟩
    have hL0 : ∀ x, ‖F x‖ ≤ max L 0 := fun x => (hL x).trans (le_max_left _ _)
    have hf : Integrable (fun x => ‖F x‖) ν :=
      Integrable.of_bound hF.norm.aestronglyMeasurable (max L 0)
        (.of_forall fun x => by simpa using hL0 x)
    have hf' : Integrable (fun x => ‖F x‖ ^ p) ν :=
      Integrable.of_bound (hF.norm.measurable.pow_const p).aestronglyMeasurable
        ((max L 0) ^ p) (.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hL0 x) hp0.le)
    have hJ := (convexOn_rpow hp).map_average_le
      (continuousOn_id.rpow_const fun _ _ => Or.inr hp0.le) isClosed_Ici
      (.of_forall fun x => show 0 ≤ ‖F x‖ from norm_nonneg _) hf hf'
    rw [average_eq, average_eq] at hJ
    simp only [smul_eq_mul] at hJ
    have hm0 : 0 < ν.real univ :=
      ENNReal.toReal_pos (fun he => hν0 (Measure.measure_univ_eq_zero.mp he)) (measure_ne_top _ _)
    have hh : (∫ x, ‖F x‖ ∂ν) ^ p ≤ (ν.real univ) ^ (p - 1) *
        ∫ x, ‖F x‖ ^ p ∂ν := by
      rw [Real.mul_rpow (inv_nonneg.mpr hm0.le) (integral_nonneg fun x => norm_nonneg _),
        Real.inv_rpow hm0.le] at hJ
      rw [Real.rpow_sub hm0, Real.rpow_one]
      calc
        _ ≤ (ν.real univ ^ p) * ((ν.real univ)⁻¹ * ∫ x, ‖F x‖ ^ p ∂ν) := by
          simpa [← mul_assoc, (Real.rpow_pos_of_pos hm0 p).ne'] using
            mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hm0.le p)
        _ = _ := by ring
    calc
      _ ≤ (∫ x, ‖F x‖ ∂ν) ^ p := Real.rpow_le_rpow (norm_nonneg _) hn hp0.le
      _ ≤ (ν.real univ) ^ (p - 1) * ∫ x, ‖F x‖ ^ p ∂ν := hh
      _ ≤ _ := by
        rw [← hi]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hm0.le (hm.trans_le hrow) (sub_nonneg.mpr hp))
          (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)

theorem integral_rpow_kernel_le [TopologicalSpace X] [SecondCountableTopology X]
    [BorelSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : X × X → ℝ) (hk : Continuous k)
    (u : X → ℝ) (hui : Integrable u μ) (hu : ∀ x, 0 ≤ u x)
    (F G : X → E) (hF : StronglyMeasurable F) (L : ℝ) (hL : ∀ x, ‖F x‖ ≤ L)
    (hG : Continuous G) (hGk : ∀ x, G x = ∫ y, k (x, y) • F y ∂μ)
    {p D K : ℝ} (hp : 1 ≤ p) (hD : 0 < D) (hK : 0 ≤ K)
    (hrow : ∀ x, (∫ y, |k (x, y)| ∂μ) ≤ D)
    (hcol : ∀ y, (∫ x, |k (x, y)| ∂μ) ≤ D)
    (hratio : ∀ x y, k (x, y) ≠ 0 → u x ≤ K * u y) :
    (∫ x, u x * ‖G x‖ ^ p ∂μ) ≤ D ^ p * K * ∫ y, u y * ‖F y‖ ^ p ∂μ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hB' (x y : X) : |k (x, y)| ≤ B := by
    simpa [Real.norm_eq_abs] using hB (x, y) (mem_univ _)
  let g : X → ℝ := fun y => ‖F y‖ ^ p
  have hg : Measurable g := hF.norm.measurable.pow_const _
  have hg0 (y : X) : 0 ≤ g y := Real.rpow_nonneg (norm_nonneg _) _
  have hgB (y : X) : ‖g y‖ ≤ (max L 0) ^ p := by
    rw [Real.norm_of_nonneg (hg0 y)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((hL y).trans (le_max_left _ _))
      (zero_le_one.trans hp)
  have hprod : Integrable (fun z : X × X => u z.1 * (|k z| * g z.2)) (μ.prod μ) := by
    apply (hui.comp_fst μ).mul_bdd (c := B * (max L 0) ^ p)
      (continuous_abs.measurable.comp hk.measurable |>.mul (hg.comp measurable_snd)
        |>.aestronglyMeasurable)
    exact .of_forall fun z => by
      change ‖|k z| * g z.2‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, abs_abs]
      exact mul_le_mul (hB' z.1 z.2) (hgB z.2) (norm_nonneg _)
        ((abs_nonneg _).trans (hB' z.1 z.2))
  let Dp := D ^ (p - 1)
  have hDp : 0 ≤ Dp := Real.rpow_nonneg hD.le _
  have hGi : Integrable (fun x => u x * ‖G x‖ ^ p) μ := by
    have hcont : Continuous (fun x => ‖G x‖ ^ p) :=
      hG.norm.rpow_const fun _ => Or.inr (zero_le_one.trans hp)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact hui.mul_bdd hcont.aestronglyMeasurable (.of_forall fun x => hC x (mem_univ _))
  have hcolu (y : X) : (∫ x, u x * (|k (x, y)| * g y) ∂μ) ≤ K * u y * D * g y := by
    have hi : Integrable (fun x => u x * (|k (x, y)| * g y)) μ := by
      refine hui.mul_bdd (c := B * ‖g y‖) ((continuous_abs.comp (hk.comp (by fun_prop))).mul
        continuous_const).aestronglyMeasurable (.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, abs_abs]
      exact mul_le_mul_of_nonneg_right (hB' x y) (norm_nonneg (g y))
    have hj : Integrable (fun x => K * u y * (|k (x, y)| * g y)) μ := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact continuous_const.mul
          ((continuous_abs.comp (hk.comp (by fun_prop))).mul continuous_const)
      · exact HasCompactSupport.of_compactSpace _
    calc
      _ ≤ ∫ x, K * u y * (|k (x, y)| * g y) ∂μ := by
        apply integral_mono hi hj
        intro x
        by_cases hz : k (x, y) = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_right (hratio x y hz) (mul_nonneg (abs_nonneg _) (hg0 y))
      _ = K * u y * (∫ x, |k (x, y)| ∂μ) * g y := by
        rw [integral_const_mul, integral_mul_const]
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcol y) (mul_nonneg hK (hu y))) (hg0 y)
  calc
    _ ≤ Dp * ∫ x, ∫ y, u x * (|k (x, y)| * g y) ∂μ ∂μ := by
      rw [← integral_const_mul]
      apply integral_mono hGi (hprod.integral_prod_left.const_mul Dp)
      intro x
      have hi := weightedJensen μ (fun y => k (x, y)) (hk.measurable.comp (by fun_prop))
        B (hB' x) F hF L hL hp (hrow x)
      rw [← hGk x] at hi
      change u x * ‖G x‖ ^ p ≤ Dp * ∫ y, u x * (|k (x, y)| * g y) ∂μ
      rw [integral_const_mul, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left hi (hu x)
    _ = Dp * ∫ y, ∫ x, u x * (|k (x, y)| * g y) ∂μ ∂μ := by
      rw [integral_integral_swap hprod]
    _ ≤ Dp * ∫ y, K * u y * D * g y ∂μ := by
      apply mul_le_mul_of_nonneg_left _ hDp
      apply integral_mono hprod.integral_prod_right _ hcolu
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (hui.mul_bdd hg.aestronglyMeasurable (.of_forall hgB)).const_mul (K * D)
    _ = _ := by
      simp_rw [show ∀ y, K * u y * D * g y = (K * D) * (u y * g y) by intro y; ring,
        integral_const_mul]
      have hpow : Dp * D = D ^ p := by
        dsimp [Dp]
        calc
          _ = D ^ (p - 1) * D ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hD, sub_add_cancel]
      rw [show ∀ a : ℝ, Dp * (K * D * a) = (Dp * D) * K * a by intro a; ring, hpow]

end SigmaModel.Bg.ZonalWeighted
