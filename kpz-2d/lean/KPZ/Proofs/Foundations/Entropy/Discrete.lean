module

public import KPZ.Statements.Sec09a.Information
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Entropy of a discrete law against weights

Gibbs' inequality for a discrete probability measure `ν` and weights `e^{-f}`:
`Ent(ν) ≤ ∫ f dν + log ∑ e^{-f}` (comparison with weights, Section 9.1).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.Entropy

variable {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]

/-- `p log (p / q) ≥ p - q` in the form `-p log p ≤ -p log q + q - p`. -/
private lemma negMulLog_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ -p * Real.log q + q - p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at h
    have h2 : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h hp.le
    have h3 : p * (q / p - 1) = q - p := by field_simp
    rw [Real.negMulLog]
    nlinarith

private lemma summable_real_singleton (ν : Measure β) [IsProbabilityMeasure ν] {g : β → ℝ}
    (hg : Integrable g ν) (hg0 : ∀ a, 0 ≤ g a) : Summable fun a => ν.real {a} * g a := by
  have := hg
  rw [← Measure.sum_smul_dirac ν] at this
  simpa [Real.norm_of_nonneg (hg0 _), measureReal_def] using
    this.summable_of_dirac (x := fun a : β => a)

/-- **Gibbs' inequality for a discrete law**: for `f ≥ 0` with `f ∈ L¹(ν)` and `∑ e^{-f} < ∞`,
`∑_a -ν{a} log ν{a} ≤ ∫ f dν + log ∑_a e^{-f(a)}`. -/
theorem tsum_ofReal_negMulLog_le (ν : Measure β) [IsProbabilityMeasure ν] (f : β → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf : Integrable f ν) (hW : Summable fun a => Real.exp (-f a)) :
    ∑' a, ENNReal.ofReal (Real.negMulLog (ν.real {a})) ≤
      ENNReal.ofReal (∫ a, f a ∂ν + Real.log (∑' a, Real.exp (-f a))) := by
  set p : β → ℝ := fun a => ν.real {a} with hpdef
  have hp0 : ∀ a, 0 ≤ p a := fun a => measureReal_nonneg
  have hp1 : ∀ a, p a ≤ 1 := fun a => measureReal_le_one
  have hsf : Summable fun a => p a * f a := summable_real_singleton ν hf hf0
  have hsp : Summable p := by
    simpa using summable_real_singleton ν (integrable_const (1 : ℝ)) (fun _ => zero_le_one)
  have hp_sum : ∑' a, p a = 1 := by
    have := integral_countable (μ := ν) (integrable_const (1 : ℝ))
    simpa using this.symm
  have hfint : ∫ a, f a ∂ν = ∑' a, p a * f a := by
    rw [integral_countable hf]; rfl
  set W : ℝ := ∑' a, Real.exp (-f a) with hWdef
  have hWpos : 0 < W := by
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure ν
    exact hW.tsum_pos (fun a => (Real.exp_pos _).le) a₀ (Real.exp_pos _)
  set r : β → ℝ := fun a => p a * f a + p a * Real.log W + Real.exp (-f a) / W - p a with hr
  have hrs : Summable r :=
    (((hsf.add (hsp.mul_right _)).add (hW.div_const W)).sub hsp)
  have hrle : ∀ a, Real.negMulLog (p a) ≤ r a := fun a => by
    have hq : 0 < Real.exp (-f a) / W := div_pos (Real.exp_pos _) hWpos
    have h := negMulLog_le (hp0 a) hq
    have hlog : Real.log (Real.exp (-f a) / W) = -f a - Real.log W := by
      rw [Real.log_div (Real.exp_pos _).ne' hWpos.ne', Real.log_exp]
    rw [hlog] at h
    simp only [hr]; linarith
  have hr0 : ∀ a, 0 ≤ r a := fun a =>
    (Real.negMulLog_nonneg (hp0 a) (hp1 a)).trans (hrle a)
  have hrsum : ∑' a, r a = ∫ a, f a ∂ν + Real.log W := by
    simp only [hr]
    rw [(((hsf.add (hsp.mul_right _)).add (hW.div_const W))).tsum_sub hsp,
      (hsf.add (hsp.mul_right _)).tsum_add (hW.div_const W), hsf.tsum_add (hsp.mul_right _),
      tsum_mul_right, tsum_div_const, hp_sum, hfint, ← hWdef, div_self hWpos.ne']
    ring
  calc ∑' a, ENNReal.ofReal (Real.negMulLog (ν.real {a}))
      ≤ ∑' a, ENNReal.ofReal (r a) :=
        ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal (hrle a)
    _ = ENNReal.ofReal (∑' a, r a) := (ENNReal.ofReal_tsum_of_nonneg hr0 hrs).symm
    _ = _ := by rw [hrsum]

end KPZ.Foundations.Entropy
