module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Moments from an averaged exponential tail

The layer-cake calculation for the positive part of the height in
the proof of Lemma 9.20.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

public theorem exp_tail_moment (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ B : ℝ → ℝ, (∀ p, 0 ≤ B p) ∧
    ∀ (E : Type) [MeasurableSpace E] (n : ℕ) (μ : ℕ → Measure E)
      (_ : ∀ j < n, IsFiniteMeasure (μ j))
      (F : ℕ → E → ℝ) (_ : ∀ j < n, Measurable (F j))
      (_ : ∀ j < n, ∀ x, 0 ≤ F j x),
      (∀ z : ℝ, 0 < z →
        ∑ j ∈ Finset.range n, μ j {x | z < F j x} ≤
          ENNReal.ofReal (n * (C * Real.exp (-(c * z))))) →
      ∀ p : ℝ, 1 ≤ p →
        (∑ j ∈ Finset.range n, ∫⁻ x, ENNReal.ofReal (F j x ^ p) ∂μ j) ≤
          ENNReal.ofReal (n * B p) := by
  let k (p z : ℝ) := z ^ (p - 1) * Real.exp (-(c * z))
  let L (p : ℝ) := ∫⁻ z in Ioi 0, ENNReal.ofReal (k p z)
  refine ⟨fun p => (ENNReal.ofReal p * ENNReal.ofReal C * L p).toReal,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  intro E _ n μ hμ F hF hFn ht p hp
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hki : IntegrableOn (k p) (Ioi 0) := by
    have I := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := p - 1) (b := c) (by linarith) one_pos hc
    simpa only [k, Real.rpow_one, neg_mul] using I
  have hkpos : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] k p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
  have hL : L p ≠ ⊤ := ((hasFiniteIntegral_iff_ofReal hkpos).mp hki.hasFiniteIntegral).ne
  have hfin : ENNReal.ofReal p * ENNReal.ofReal C * L p ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hL
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hfin]
  have hset (j : ℕ) (hj : j ∈ Finset.range n) :
      Measurable (fun z : ℝ => μ j {x | z < F j x}) := by
    have := hμ j (Finset.mem_range.mp hj)
    exact measurable_measure_prodMk_left
      (ν := μ j) (measurableSet_lt measurable_fst ((hF j (Finset.mem_range.mp hj)).comp measurable_snd))
  calc
    _ = ENNReal.ofReal p *
        ∑ j ∈ Finset.range n, ∫⁻ z in Ioi 0,
          μ j {x | z < F j x} * ENNReal.ofReal (z ^ (p - 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => lintegral_rpow_eq_lintegral_meas_lt_mul (μ j)
        (Eventually.of_forall (hFn j (Finset.mem_range.mp hj)))
        (hF j (Finset.mem_range.mp hj)).aemeasurable hp₀
    _ = ENNReal.ofReal p * ∫⁻ z in Ioi 0,
        (∑ j ∈ Finset.range n, μ j {x | z < F j x}) * ENNReal.ofReal (z ^ (p - 1)) := by
      rw [← lintegral_finsetSum]
      · simp_rw [Finset.sum_mul]
      · exact fun j hj => (hset j hj).mul
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    _ ≤ ENNReal.ofReal p * ∫⁻ z in Ioi 0, (n * ENNReal.ofReal C) * ENNReal.ofReal (k p z) := by
      apply mul_le_mul_right _ _
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hh := ht z hz
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul hC] at hh
      refine (mul_le_mul_left hh _).trans_eq ?_
      dsimp only [k]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _)]
      ac_rfl
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top)]
      unfold L
      ac_rfl

end KPZ.TiltProof
