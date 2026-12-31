module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Taylor coefficients of paired-root logarithms
P2:L5268–5273. The logarithm of a finite product has the sum of the
individual coefficients near the normalized origin.
-/

public section

namespace SigmaModel
namespace EntropyRootAnalysis

open Filter Set Finset
open scoped Topology

/-- Coefficient of order `n` in the logarithm of `1 + a z²`. -/
noncomputable def pairCoeff (a : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then (-1 : ℝ) ^ (n / 2 + 1) * a ^ (n / 2) / (n / 2 : ℕ) else 0

@[simp] theorem pairCoeff_even (a : ℝ) (n : ℕ) :
    pairCoeff a (2 * n) = (-1 : ℝ) ^ (n + 1) * a ^ n / n := by
  simp [pairCoeff]

@[simp] theorem pairCoeff_odd (a : ℝ) (n : ℕ) : pairCoeff a (2 * n + 1) = 0 := by
  simp [pairCoeff, show (2 * n + 1) % 2 = 1 by omega]

@[simp] theorem pairCoeff_zero (a : ℝ) : pairCoeff a 0 = 0 := by
  simp [pairCoeff]

private theorem pair_hasSum (a : ℝ) (z : ℂ) (hz : ‖(a : ℂ) * z ^ 2‖ < 1) :
    HasSum (fun n : ℕ => z ^ n * (pairCoeff a n : ℂ))
      (Complex.log (1 + (a : ℂ) * z ^ 2)) := by
  have he : HasSum (fun n : ℕ => z ^ (2 * n) * (pairCoeff a (2 * n) : ℂ))
      (Complex.log (1 + (a : ℂ) * z ^ 2)) := by
    refine (Complex.hasSum_taylorSeries_log hz).congr_fun (fun n => ?_)
    rw [pairCoeff_even]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, mul_pow, pow_mul]
    ring
  have ho : HasSum (fun n : ℕ => z ^ (2 * n + 1) * (pairCoeff a (2 * n + 1) : ℂ)) 0 := by
    simp only [pairCoeff_odd, Complex.ofReal_zero, mul_zero]
    exact hasSum_zero
  have hh := HasSum.even_add_odd (f := fun n : ℕ => z ^ n * (pairCoeff a n : ℂ)) he ho
  simpa only [add_zero] using hh

private theorem pair_hasSeries (a : ℝ) :
    HasFPowerSeriesAt (fun z : ℂ => Complex.log (1 + (a : ℂ) * z ^ 2))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (pairCoeff a n : ℂ))) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  have hc : ContinuousAt (fun z : ℂ => ‖(a : ℂ) * z ^ 2‖) 0 := by fun_prop
  have hsmall : ∀ᶠ z : ℂ in 𝓝 0, ‖(a : ℂ) * z ^ 2‖ < 1 := by
    apply hc.eventually_mem (s := Iio (1 : ℝ))
    exact Iio_mem_nhds (by simp)
  filter_upwards [hsmall] with z hz
  simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] using
    pair_hasSum a z hz

/-- Taylor coefficients of the normalized quadratic logarithm. -/
theorem pair_deriv (a : ℝ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => Complex.log (1 + (a : ℂ) * z ^ 2)) 0 /
      (n.factorial : ℂ) = (pairCoeff a n : ℂ) := by
  have h := pair_hasSeries a
  have h' := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ h') n

/-- A finite product of functions equal to one at zero has, locally, the
logarithm given by the sum of the principal logarithms. -/
theorem log_prod_eventuallyEq {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hcont : ∀ i ∈ s, ContinuousAt (f i) 0) (h0 : ∀ i ∈ s, f i 0 = 1) :
    (fun z => Complex.log (∏ i ∈ s, f i z)) =ᶠ[𝓝 0]
      (fun z => ∑ i ∈ s, Complex.log (f i z)) := by
  classical
  let L := fun z => ∑ i ∈ s, Complex.log (f i z)
  have hL : ContinuousAt L 0 := by
    have hc (i : ι) (hi : i ∈ s) : ContinuousAt (fun z => Complex.log (f i z)) 0 :=
      (hcont i hi).clog (by rw [h0 i hi]; simp)
    change ContinuousAt (fun z => ∑ i ∈ s, Complex.log (f i z)) 0
    clear hcont h0
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hc i (Finset.mem_insert_self ..)).add
        (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))
  have hL0 : L 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [h0 i hi, Complex.log_one]
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), (L z).im ∈ Ioo (-Real.pi) Real.pi := by
    apply (Complex.continuous_im.continuousAt.comp hL).eventually_mem
    change Ioo (-Real.pi) Real.pi ∈ 𝓝 (L 0).im
    rw [hL0, Complex.zero_im]
    exact Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i ∈ s, f i z ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact (hcont i hi).eventually_mem (s := {0}ᶜ) (by rw [h0 i hi]; simp)
  filter_upwards [hb, hn] with z hz hn
  have he : Complex.exp (L z) = ∏ i ∈ s, f i z := by
    change Complex.exp (∑ i ∈ s, Complex.log (f i z)) = _
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl (fun i hi => Complex.exp_log (hn i hi))
  rw [← he, Complex.log_exp hz.1 hz.2.le]

end EntropyRootAnalysis
end SigmaModel
