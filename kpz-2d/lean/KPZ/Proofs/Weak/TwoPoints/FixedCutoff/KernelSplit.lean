module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.NoiseCovariance
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.HeatDuhamel.Gap
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec07.Tests.Cell
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Paper 1, Remark 6.7, step 1: the kernel `a_{d,l}` from the covariance

With `c(X) = ∫_0^∞ (k_{2r}(X) - l⁻²) dr`, `c₁(y) = ∫_0^∞ (k_{2r+1}(y) - l⁻²) dr` and
`c₂ = ∫_0^∞ (k_{2r+2}(0) - l⁻²) dr`:
`∫_{𝕋_l} p^l_1(w) c(y - w) dw = c₁(y)`, `∫_{𝕋_l} p^l_1(w) c₁(w) dw = c₂`, and
`a_{d,l}(y, z) = c(y - z) - 2 c₁(y) - 2 c₁(z) + 3 c₂` (the shift `σ = r + 1`, using
`1 - 2 - 2 + 3 = 0` to subtract the constant mode).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

open Foundations.HeightHeat

variable (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)

/-- `c₁(y) = ∫_0^∞ (k_{2r+1}(y) - l⁻²) dr`. -/
def cov1 (y : Plane) : ℝ := ∫ r in Ioi (0 : ℝ), (kt η d l (2 * r + 1) y - zeroMode l)

/-- `c₂ = ∫_0^∞ (k_{2r+2}(0) - l⁻²) dr`. -/
def cov2 : ℝ := ∫ r in Ioi (0 : ℝ), (kt η d l (2 * r + 2) 0 - zeroMode l)

variable {η d l}

/-- The exponential bound on `k_{2r+b} - l⁻²`. -/
theorem kt_shift_decay (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ b : ℝ, 0 ≤ b → ∀ r : ℝ, 0 < r → ∀ X,
      |kt η d l (2 * r + b) X - zeroMode l| ≤ M * Real.exp (-c * r) := by
  obtain ⟨c, M, hc, hM, h⟩ := kt_decay (η := η) hd hd1 hl hlt
  refine ⟨2 * c, M, by positivity, hM, fun b hb r hr X => ?_⟩
  refine (h _ (by positivity) X).trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact Real.exp_le_exp.2 (by nlinarith)

theorem measurable_kt_shift (b : ℝ) :
    Measurable fun p : ℝ × Plane => kt η d l (2 * p.1 + b) p.2 - zeroMode l :=
  (measurable_kt.comp (((measurable_const.mul measurable_fst).add_const b).prodMk
    measurable_snd)).sub_const _

theorem integrableOn_kt_shift (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) {b : ℝ}
    (hb : 0 ≤ b) (X : Plane) :
    IntegrableOn (fun r => kt η d l (2 * r + b) X - zeroMode l) (Ioi 0) := by
  obtain ⟨c, M, hc, hM, h⟩ := kt_shift_decay (η := η) hd hd1 hl hlt
  refine ((exp_neg_integrableOn_Ioi 0 hc).const_mul M).mono'
    ((measurable_kt_shift b).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_))
  rw [Real.norm_eq_abs]
  exact h b hb r hr X

/-- Fubini on `𝕋_l × (0, ∞)` for an exponentially decaying integrand. -/
theorem integral_cell_Ioi_swap {F : ℝ → Plane → ℝ} (hF : Measurable (Function.uncurry F))
    {c M : ℝ} (hc : 0 < c) (hb : ∀ r : ℝ, 0 < r → ∀ w, |F r w| ≤ M * Real.exp (-c * r))
    {ψ : Plane → ℝ} (hψm : Measurable ψ) (hψ : IntegrableOn ψ (cell l)) :
    ∫ w in cell l, ψ w * ∫ r in Ioi 0, F r w = ∫ r in Ioi 0, ∫ w in cell l, ψ w * F r w := by
  simp_rw [← integral_const_mul]
  refine integral_integral_swap ?_
  have hm : Measurable (Function.uncurry fun w r => ψ w * F r w) :=
    (hψm.comp measurable_fst).mul (hF.comp (measurable_snd.prodMk measurable_fst))
  refine (hψ.norm.mul_prod ((exp_neg_integrableOn_Ioi 0 hc).const_mul M)).mono'
    hm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict, ae_restrict_iff' ((KPZ.Maps.measurableSet_cell l).prod
    measurableSet_Ioi)]
  refine ae_of_all _ fun p hp => ?_
  change ‖ψ p.1 * F p.2 p.1‖ ≤ ‖ψ p.1‖ * (M * Real.exp (-c * p.2))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb p.2 hp.2 p.1) (abs_nonneg _)

theorem integrableOn_P1 (hl : 1 ≤ l) (hlt : l < ⊤) :
    IntegrableOn (periodize l (heatKernel 1)) (cell l) :=
  Integrable.of_integral_ne_zero (by
    rw [NormalizedTest.kernel_cell_mass (zero_lt_one.trans_le hl) hlt]; exact one_ne_zero)

theorem measurable_P1 : Measurable (periodize l (heatKernel 1)) :=
  (Foundations.Killing.measurable_periodized_heat l).comp (measurable_const.prodMk measurable_id)

theorem P1_bounded (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ B : ℝ, ∀ x, |periodize l (heatKernel 1) x| ≤ B := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hc : Continuous (periodize l (heatKernel 1)) :=
    (freeHeat_periodized_spatial (ENNReal.toReal_pos hl0.ne' hlt.ne).ne' one_pos).1.continuous
  exact Foundations.Tools.bounded_of_periodic hl0 hlt (h := ⟨_, hc⟩)
    (fun _ hb y => WeightAux.periodize_add_lattice l _ y hb)

theorem integrableOn_P1_mul_kt (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) {s : ℝ}
    (hs : 0 < s) (y : Plane) :
    IntegrableOn (fun w => periodize l (heatKernel 1) w * kt η d l s (w - y)) (cell l) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨B, hB⟩ := P1_bounded hl hlt
  refine Foundations.HeatDuhamel.integrable_cell_of_bound hl0 hlt
    (measurable_P1.mul ((measurable_kt.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_id.sub_const y))) (K := B * rescale d η.autocorr 0) fun w => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kt_nonneg hd hd1 hl hlt hs _)]
  exact mul_le_mul (hB w) (kt_le hd hd1 hl hlt hs _) (kt_nonneg hd hd1 hl hlt hs _)
    ((abs_nonneg _).trans (hB w))

/-- The general step: `∫_{𝕋_l} p^l_1(w) (∫_0^∞ (k_{2r+b}(w - y) - l⁻²) dr) dw
= ∫_0^∞ (k_{2r+b+1}(y) - l⁻²) dr`. -/
theorem integral_cell_P1_shift (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) {b : ℝ}
    (hb : 0 ≤ b) (y : Plane) :
    ∫ w in cell l, periodize l (heatKernel 1) w *
        ∫ r in Ioi 0, (kt η d l (2 * r + b) (w - y) - zeroMode l) =
      ∫ r in Ioi 0, (kt η d l (2 * r + (b + 1)) y - zeroMode l) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨c, M, hc, hM, h⟩ := kt_shift_decay (η := η) hd hd1 hl hlt
  have hF : Measurable (Function.uncurry fun r w => kt η d l (2 * r + b) (w - y) - zeroMode l) :=
    (measurable_kt.comp (((measurable_const.mul measurable_fst).add_const b).prodMk
      (measurable_snd.sub_const y))).sub_const _
  rw [integral_cell_Ioi_swap hF hc (fun r hr w => h b hb r hr _) measurable_P1
    (integrableOn_P1 hl hlt)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < 2 * r + b := by have : (0 : ℝ) < r := hr; positivity
  simp only [mul_sub]
  rw [integral_sub (integrableOn_P1_mul_kt hd hd1 hl hlt hr' y)
    ((integrableOn_P1 hl hlt).mul_const _), integral_cell_heat_kt hd hd1 hl hlt hr' y,
    integral_mul_const, NormalizedTest.kernel_cell_mass hl0 hlt, one_mul, add_assoc]

/-- `∫_{𝕋_l} p^l_1(w) c(y - w) dw = c₁(y)`. -/
theorem integral_cell_P1_covL (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (y : Plane) :
    ∫ w in cell l, periodize l (heatKernel 1) w * covL η d l (y - w) = cov1 η d l y := by
  have h := integral_cell_P1_shift (η := η) hd hd1 hl hlt le_rfl y
  simp only [add_zero, zero_add] at h
  rw [cov1, ← h]
  refine setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l) fun w _ => ?_
  rw [covL, show y - w = -(w - y) by abel]
  simp only [kt_neg]

/-- `∫_{𝕋_l} p^l_1(w) c₁(w) dw = c₂`. -/
theorem integral_cell_P1_cov1 (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∫ w in cell l, periodize l (heatKernel 1) w * cov1 η d l w = cov2 η d l := by
  have h := integral_cell_P1_shift (η := η) hd hd1 hl hlt zero_le_one 0
  simp only [sub_zero, one_add_one_eq_two] at h
  rw [cov2, ← h]
  rfl

end KPZ.Weak.TwoPoints.FixedCutoff
