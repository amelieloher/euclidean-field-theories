module

import KPZ.Proofs.Common.CellTests
public import KPZ.Proofs.Sec07.Skew.TestTransform
public import KPZ.Proofs.Foundations.LinearField.Transform
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.LinearField.SmoothSeries
import KPZ.Proofs.Sec07.Covariance.CellFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pairing the three periodized tests with absolutely convergent spatial Fourier
series. The support and cell argument adapts KPZ's
`KPZ.Proofs.Sec07.Covariance.TestPairing` to a general test of the same support. -/

open MeasureTheory Set Function
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Covariance (cell_coord_iff angularTransform angularTransform_eq phase)
open Foundations.LinearField

public theorem test_character_integral {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : Function.support f ⊆ Metric.closedBall 0 (5 / 16)) (k : Plane) :
    (∫ x in cell l, (periodize l f x : ℂ) * character k x) = angularTransform f (-k) := by
  rw [angularTransform_eq]
  simp only [neg_neg]
  change (∫ x in cell l, (periodize l f x : ℂ) * character k x) =
    ∫ x, (f x : ℂ) * character k x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cell l)
    (f := fun x => (f x : ℂ) * character k x) (fun x hx => by
      rw [notMem_support.mp (fun h => hx (KPZ.cell_contains_test hl hlt hf h)),
        Complex.ofReal_zero, zero_mul])]
  exact setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l) fun x hx => by
    rw [KPZ.periodize_eq_on_cell hl hlt hf hx]

public theorem test_periodized_data {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf : Function.support f ⊆ Metric.closedBall 0 (5 / 16))
    (hzero : angularTransform f 0 = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (periodize l f) ∧ IsPeriodic l (periodize l f) ∧ cellMean l (periodize l f) = 0 := by
  have hc := Foundations.Profile.contDiff_periodize (zero_lt_one.trans_le hl) hs
    (R := 5 / 16) (fun x hx => notMem_support.mp fun hx' =>
      hx.not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hf hx'))
  have hper : IsPeriodic l (periodize l f) :=
    fun a ha x => WeightAux.periodize_add_lattice l f x ha
  have hi := test_character_integral hl hlt hf 0
  simp only [character, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one, integral_complex_ofReal, neg_zero, hzero] at hi
  refine ⟨hc, hper, ?_⟩
  rw [cellMean, Complex.ofReal_eq_zero.mp hi, mul_zero]

public theorem test_series_hasSum {ι : Type*} [Countable ι] {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {f : Plane → ℝ}
    (hs : Continuous (periodize l f))
    (hf : Function.support f ⊆ Metric.closedBall 0 (5 / 16))
    {u : Plane → ℝ} (c : ι → ℂ) (k : ι → Plane) (hc : Summable (fun i => ‖c i‖))
    (hu : ∀ x, HasSum (fun i => c i * character (k i) x) (u x : ℂ)) :
    HasSum (fun i => c i * angularTransform f (-k i))
      ((∫ x in cell l, periodize l f x * u x : ℝ) : ℂ) := by
  let G (i : ι) (x : Plane) := c i * ((periodize l f x : ℂ) * character (k i) x)
  have hG (i : ι) : IntegrableOn (G i) (cell l) :=
    integrable_cell_continuous (zero_lt_one.trans_le hl) hlt
      (continuous_const.mul ((Complex.continuous_ofReal.comp hs).mul (continuous_character _)))
  have hb : ∀ x i, ‖G i x‖ = ‖c i‖ * ‖periodize l f x‖ := by
    intro x i
    simp only [G, norm_mul, norm_character, mul_one, Complex.norm_real]
  have hsum : Summable (fun i => ∫ x in cell l, ‖G i x‖) := by
    simp_rw [hb, integral_const_mul]
    exact hc.mul_right _
  have hi := hasSum_integral_of_summable_integral_norm hG hsum
  have he (x : Plane) : (∑' i, G i x) = ((periodize l f x * u x : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← ((hu x).mul_left (periodize l f x : ℂ)).tsum_eq]
    exact tsum_congr fun i => by unfold G; ring
  simp_rw [he, integral_complex_ofReal] at hi
  refine hi.congr_fun fun i => ?_
  dsimp only [G]
  rw [integral_const_mul, test_character_integral hl hlt hf]

end KPZ.Skew
