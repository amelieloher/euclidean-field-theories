module

public import KPZ.Statements.Sec05.Grid
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.Algebra.Order.Floor.Ring
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization

/-!
# The heat weights of lattice lifts

The summability argument holds for every strictly positive finite period.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private def grid_latticeMap (a : ℝ) (m : Fin 2 → ℤ) : Plane :=
  a • WithLp.toLp 2 (fun i => (m i : ℝ))

private theorem grid_latticeMap_injective {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (grid_latticeMap a) := by
  intro m n h
  funext i
  have hi := congrArg (fun x : Plane => x i) h
  change a * (m i : ℝ) = a * (n i : ℝ) at hi
  exact_mod_cast mul_left_cancel₀ ha hi

private noncomputable def grid_latticeEquiv (l : ℝ≥0∞) (ha : l.toReal ≠ 0) :
    (Fin 2 → ℤ) ≃ lattice l :=
  Equiv.ofInjective (grid_latticeMap l.toReal) (grid_latticeMap_injective ha)

private theorem grid_summable_lattice_heat_zero (a : ℝ) {s : ℝ} (ha : a ≠ 0) (hs : 0 < s) :
    Summable (fun m : Fin 2 → ℤ => heatKernel s (-grid_latticeMap a m)) := by
  let b := a ^ 2 / (2 * s)
  let f : ℤ → ℝ := fun k => Real.exp (-b * (k : ℝ) ^ 2)
  have hsum : Summable f := KPZ.summable_int_gaussian (by dsimp only [b]; positivity)
  have hprod := summable_mul_of_summable_norm hsum.norm hsum.norm
  have hmul := (finTwoArrowEquiv ℤ).summable_iff.mpr hprod
  refine (hmul.mul_left ((2 * Real.pi * s)⁻¹)).congr (fun m => ?_)
  have hc (i : Fin 2) : grid_latticeMap a m i = a * (m i : ℝ) := rfl
  change (2 * Real.pi * s)⁻¹ * (f (m 0) * f (m 1)) = heatKernel s (-grid_latticeMap a m)
  rw [heatKernel, norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hc, hc]
  simp only [f, ← Real.exp_add]
  congr 2
  dsimp only [b]
  field_simp
  ring

private theorem grid_centered_bound {a : ℝ} (ha : 0 < a) (x : Plane) :
    ∃ k : Fin 2 → ℤ, ∀ m : Fin 2 → ℤ,
      ‖grid_latticeMap (a / 2) m‖ ≤ ‖x - grid_latticeMap a (m + k)‖ := by
  let k : Fin 2 → ℤ := fun i => ⌊x i / a + 1 / 2⌋
  refine ⟨k, fun m => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  have hx₀ : (k i : ℝ) ≤ x i / a + 1 / 2 := Int.floor_le _
  have hx₁ : x i / a + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
  have hx₂ : |x i - a * (k i : ℝ)| ≤ a / 2 := by
    rw [abs_le]
    constructor
    · have h := (le_div_iff₀ ha).mp (show (k i : ℝ) - 1 / 2 ≤ x i / a by linarith)
      linarith
    · have h := (div_le_iff₀ ha).mp (show x i / a ≤ (k i : ℝ) + 1 / 2 by linarith)
      linarith
  change (a / 2 * (m i : ℝ)) ^ 2 ≤ (x i - a * ((m + k) i : ℝ)) ^ 2
  by_cases hm : m i = 0
  · simpa only [hm, Int.cast_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      sq_nonneg (x i - a * ((m + k) i : ℝ))
  have hm₁ : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have he : a * (m i : ℝ) = x i - a * (k i : ℝ) - (x i - a * ((m + k) i : ℝ)) := by
    rw [Pi.add_apply, Int.cast_add]
    ring
  have ht := abs_sub (x i - a * (k i : ℝ)) (x i - a * ((m + k) i : ℝ))
  rw [← he, abs_mul, abs_of_pos ha] at ht
  have hle : |a / 2 * (m i : ℝ)| ≤ |x i - a * ((m + k) i : ℝ)| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < a / 2)]
    nlinarith only [ht, hx₂, mul_le_mul_of_nonneg_left hm₁ ha.le]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

public theorem grid_summable_heat {l : ℝ≥0∞} (hl : 0 < l.toReal) {B : ℝ}
    (hB : 0 < B) (x : Plane) :
    Summable (fun β : lattice l => heatKernel B (x - β)) := by
  obtain ⟨k, hk⟩ := grid_centered_bound hl x
  let e := (Equiv.addRight k).trans (grid_latticeEquiv l hl.ne')
  apply e.summable_iff.mp
  apply Summable.of_nonneg_of_le
    (fun m => resolvent_heatKernel_nonneg hB.le (x - (e m : Plane)))
    (fun m => ?_) (grid_summable_lattice_heat_zero (l.toReal / 2) (by positivity) hB)
  apply KPZ.resolvent_heatKernel_radial_le hB
  rw [norm_neg]
  exact hk m

private theorem grid_periodized_heat_pos {l : ℝ≥0∞} (hl : 0 < l.toReal) {B : ℝ}
    (hB : 0 < B) (x : Plane) : 0 < periodize l (heatKernel B) x := by
  have h := (grid_summable_heat hl hB x).le_tsum ⟨0, WeightAux.zero_mem_lattice l⟩
    (fun β _ => (KPZ.Foundations.HeightHeat.kernel_pos hB (x - β)).le)
  exact (KPZ.Foundations.HeightHeat.kernel_pos hB _).trans_le h

public theorem grid_liftedMeans_probability {l : ℝ≥0∞} (hl : 0 < l.toReal) {B : ℝ}
    (hB : 0 < B) (A : Measure Plane) [IsProbabilityMeasure A] :
    IsProbabilityMeasure (liftedMeans l B A) := by
  let : Countable (lattice l) := (Set.countable_range (grid_latticeMap l.toReal)).to_subtype
  let f (β : lattice l) (y : Plane) :=
    ENNReal.ofReal (heatKernel B (y + β) / periodize l (heatKernel B) y)
  have hc : Continuous (heatKernel B) := by unfold heatKernel; fun_prop
  have hden : Measurable (periodize l (heatKernel B)) :=
    Measurable.tsum fun β => hc.measurable.comp (measurable_id.sub_const (β : Plane))
  have hf (β : lattice l) : Measurable (f β) :=
    (hc.measurable.comp (measurable_id.add_const (β : Plane))).div hden |>.ennreal_ofReal
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β, WeightAux.neg_mem_lattice β.property⟩
      invFun := fun β => ⟨-β, WeightAux.neg_mem_lattice β.property⟩
      left_inv := fun β => Subtype.ext (neg_neg (β : Plane))
      right_inv := fun β => Subtype.ext (neg_neg (β : Plane)) }
  have hsum (y : Plane) : ∑' β, f β y = 1 := by
    have hs := grid_summable_heat hl hB y
    have hp := grid_periodized_heat_pos hl hB y
    rw [← e.tsum_eq (fun β => f β y)]
    change (∑' β : lattice l, ENNReal.ofReal (heatKernel B (y + -β) /
      periodize l (heatKernel B) y)) = 1
    simp only [← sub_eq_add_neg]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun β : lattice l => div_nonneg (KPZ.Foundations.HeightHeat.kernel_pos hB (y - β)).le hp.le)
      (hs.div_const _), tsum_div_const]
    change ENNReal.ofReal (periodize l (heatKernel B) y /
      periodize l (heatKernel B) y) = 1
    rw [div_self hp.ne', ENNReal.ofReal_one]
  constructor
  rw [liftedMeans, Measure.sum_apply _ MeasurableSet.univ]
  have hm (β : lattice l) : Measurable (fun y : Plane => B⁻¹ • (y + (β : Plane))) := by
    fun_prop
  have he (β : lattice l) :
      ((A.withDensity (f β)).map (fun y : Plane => B⁻¹ • (y + (β : Plane)))) Set.univ =
        ∫⁻ y, f β y ∂A := by
    rw [Measure.map_apply (hm β) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∑' β : lattice l,
    ((A.withDensity (f β)).map (fun y : Plane => B⁻¹ • (y + (β : Plane)))) Set.univ) = 1
  rw [tsum_congr he]
  rw [← lintegral_tsum (fun β => (hf β).aemeasurable)]
  simp_rw [hsum, lintegral_one, measure_univ]

/-- A summable majorant for the lift probabilities of points in the centered cell. -/
public theorem grid_lift_weight_majorant :
    ∃ w : (Fin 2 → ℤ) → ℝ, Summable w ∧ (∀ m, 0 ≤ w m) ∧
      ∀ (l : ℝ≥0∞) (B : ℝ) (y : Plane) (m : Fin 2 → ℤ),
        1 ≤ l.toReal → 1 ≤ B → B ≤ 2 → (∀ i, |y i| ≤ l.toReal / 2) →
        heatKernel B (y + l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))) /
          periodize l (heatKernel B) y ≤ w m := by
  let f (n : ℤ) := Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ 2)
  have hf : Summable f := KPZ.summable_int_gaussian (by norm_num)
  let w (m : Fin 2 → ℤ) := Real.exp (1 / 4) * (f (m 0) * f (m 1))
  have hw : Summable w :=
    ((finTwoArrowEquiv ℤ).summable_iff.mpr
      (summable_mul_of_summable_norm hf.norm hf.norm)).mul_left _
  refine ⟨w, hw, fun _ => by positivity, ?_⟩
  intro l B y m hL hB hB₂ hy
  let L := l.toReal
  let β := grid_latticeMap L m
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hp := grid_periodized_heat_pos hL₀ hB₀ y
  have hpy : heatKernel B y ≤ periodize l (heatKernel B) y := by
    simpa only [periodize, sub_zero] using (grid_summable_heat hL₀ hB₀ y).le_tsum
      ⟨0, WeightAux.zero_mem_lattice l⟩
      (fun z _ => (KPZ.Foundations.HeightHeat.kernel_pos hB₀ (y - z)).le)
  have hi (i : Fin 2) :
      0 ≤ (y i + L * (m i : ℝ)) ^ 2 - (y i) ^ 2 ∧
      ((m i : ℝ) ^ 2 - 1) / 2 ≤ (y i + L * (m i : ℝ)) ^ 2 - (y i) ^ 2 := by
    let u := (m i : ℝ)
    have hcross : - L ^ 2 * |u| ≤ 2 * y i * (L * u) := by
      have hh := abs_le.mp (hy i)
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu]
        nlinarith only [mul_le_mul_of_nonneg_right hh.1
          (show 0 ≤ L * u by positivity)]
      · rw [abs_of_neg hu]
        nlinarith only [mul_le_mul_of_nonpos_right hh.2
          (show L * u ≤ 0 from mul_nonpos_of_nonneg_of_nonpos hL₀.le hu.le)]
    have hb : L ^ 2 * (|u| ^ 2 - |u|) ≤
        (y i + L * u) ^ 2 - (y i) ^ 2 := by
      rw [sq_abs]
      calc
        _ = L ^ 2 * u ^ 2 - L ^ 2 * |u| := by ring
        _ ≤ _ := by linarith only [hcross, show
          (y i + L * u) ^ 2 - (y i) ^ 2 = L ^ 2 * u ^ 2 + 2 * y i * (L * u) by ring]
    by_cases hz : m i = 0
    · simp only [hz, Int.cast_zero, mul_zero, add_zero, sub_self, le_refl, true_and, zero_pow
        (by decide : (2 : ℕ) ≠ 0)]
      norm_num
    · have h₁ : 1 ≤ |u| := by dsimp [u]; exact_mod_cast Int.one_le_abs hz
      have h₂ : 0 ≤ |u| ^ 2 - |u| := by
        nlinarith only [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr h₁)]
      have hL₂ : 1 ≤ L ^ 2 := one_le_pow₀ hL
      have hsmall := le_mul_of_one_le_left h₂ hL₂
      refine ⟨(mul_nonneg (sq_nonneg L) h₂).trans hb, le_trans ?_ (hsmall.trans hb)⟩
      nlinarith only [sq_nonneg (|u| - 1), sq_abs u]
  have hdiff : 0 ≤ ‖y + β‖ ^ 2 - ‖y‖ ^ 2 ∧
      (((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) - 2) / 2 ≤ ‖y + β‖ ^ 2 - ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change 0 ≤ (y 0 + L * (m 0 : ℝ)) ^ 2 + (y 1 + L * (m 1 : ℝ)) ^ 2 -
      ((y 0) ^ 2 + (y 1) ^ 2) ∧ _
    exact ⟨by linarith only [(hi 0).1, (hi 1).1], by
      change _ ≤ (y 0 + L * (m 0 : ℝ)) ^ 2 + (y 1 + L * (m 1 : ℝ)) ^ 2 -
        ((y 0) ^ 2 + (y 1) ^ 2)
      linarith only [(hi 0).2, (hi 1).2]⟩
  change heatKernel B (y + β) / _ ≤ w m
  refine (div_le_div_of_nonneg_left (KPZ.Foundations.HeightHeat.kernel_pos hB₀ _).le
    (KPZ.Foundations.HeightHeat.kernel_pos hB₀ _ ) hpy).trans ?_
  unfold heatKernel
  rw [mul_div_mul_left _ _ (by positivity : (2 * Real.pi * B)⁻¹ ≠ 0), ← Real.exp_sub]
  dsimp only [w, f]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh : (‖y + β‖ ^ 2 - ‖y‖ ^ 2) / 4 ≤ (‖y + β‖ ^ 2 - ‖y‖ ^ 2) / (2 * B) :=
    div_le_div_of_nonneg_left hdiff.1 (by positivity) (by linarith)
  rw [← sub_div]
  rw [show -‖y + β‖ ^ 2 - -‖y‖ ^ 2 = -(‖y + β‖ ^ 2 - ‖y‖ ^ 2) by ring, neg_div]
  linarith only [hh, hdiff.2]

end KPZ
