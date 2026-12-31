module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Weighted finite sums and the four eighth moments used in the
translated-gradient estimate, paper lines 4613–4617. -/

open MeasureTheory

namespace Phi44.Proofs.Source

private theorem product_four_sq_le (a b c d : ℝ) :
    (a * b * c * d) ^ 2 ≤ (a ^ 8 + b ^ 8 + c ^ 8 + d ^ 8) / 4 := by
  have h₁ : 2 * a ^ 4 * b ^ 4 ≤ a ^ 8 + b ^ 8 := by nlinarith only [sq_nonneg (a ^ 4 - b ^ 4)]
  have h₂ : 2 * c ^ 4 * d ^ 4 ≤ c ^ 8 + d ^ 8 := by nlinarith only [sq_nonneg (c ^ 4 - d ^ 4)]
  nlinarith only [h₁, h₂, sq_nonneg ((a * b) ^ 2 - (c * d) ^ 2)]

/-- A square-integrable product of four factors follows from their
individual eighth moments. No independence is needed. -/
public theorem product_four_sq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable (fun x => a x ^ 8) μ)
    (hb : Integrable (fun x => b x ^ 8) μ) (hc : Integrable (fun x => c x ^ 8) μ)
    (hd : Integrable (fun x => d x ^ 8) μ)
    (hm : AEStronglyMeasurable (fun x => (a x * b x * c x * d x) ^ 2) μ) :
    Integrable (fun x => (a x * b x * c x * d x) ^ 2) μ ∧
      (∫ x, (a x * b x * c x * d x) ^ 2 ∂μ) ≤
        ((∫ x, a x ^ 8 ∂μ) + (∫ x, b x ^ 8 ∂μ) + (∫ x, c x ^ 8 ∂μ) + (∫ x, d x ^ 8 ∂μ)) / 4 := by
  have hSum := (((ha.add hb).add hc).add hd).div_const 4
  have hBound (x : Ω) : ‖(a x * b x * c x * d x) ^ 2‖ ≤
      (a x ^ 8 + b x ^ 8 + c x ^ 8 + d x ^ 8) / 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact product_four_sq_le _ _ _ _
  have hInt : Integrable (fun x => (a x * b x * c x * d x) ^ 2) μ :=
    hSum.mono' hm (Filter.Eventually.of_forall hBound)
  refine ⟨hInt, (integral_mono hInt hSum (fun x => product_four_sq_le _ _ _ _)).trans_eq ?_⟩
  rw [integral_div]
  congr 1
  calc
    _ = (∫ x, a x ^ 8 + b x ^ 8 + c x ^ 8 ∂μ) + ∫ x, d x ^ 8 ∂μ :=
      integral_add ((ha.add hb).add hc) hd
    _ = _ := by
      have h := integral_add (ha.add hb) hc
      change (∫ x, a x ^ 8 + b x ^ 8 + c x ^ 8 ∂μ) =
        (∫ x, a x ^ 8 + b x ^ 8 ∂μ) + ∫ x, c x ^ 8 ∂μ at h
      rw [h, integral_add ha hb]

private theorem weighted_sq_sum {I : Type*} (s : Finset I) (w z : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * z i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * z i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * z i)
  have h₁ : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * z i) = ∑ i ∈ s, w i * z i :=
    Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw i hi)]
  have h₂ : ∑ i ∈ s, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have h₃ : ∑ i ∈ s, (Real.sqrt (w i) * z i) ^ 2 = ∑ i ∈ s, w i * z i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  simpa only [h₁, h₂, h₃] using h

/-- A finite nonnegative weighted sum with each summand bounded in
second moment by B has second moment at most B times the square of
the sum of the weights. -/
public theorem weighted_sum_second_moment {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset I) (w : I → ℝ) (z : I → Ω → ℝ) {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∀ i ∈ s, AEStronglyMeasurable (z i) μ)
    (hInt : ∀ i ∈ s, Integrable (fun x => z i x ^ 2) μ)
    (hB : ∀ i ∈ s, (∫ x, z i x ^ 2 ∂μ) ≤ B) :
    Integrable (fun x => (∑ i ∈ s, w i * z i x) ^ 2) μ ∧
      (∫ x, (∑ i ∈ s, w i * z i x) ^ 2 ∂μ) ≤ B * (∑ i ∈ s, w i) ^ 2 := by
  have hW := Finset.sum_nonneg hw
  have hR : Integrable (fun x => ∑ i ∈ s, w i * z i x ^ 2) μ :=
    integrable_finsetSum s fun i hi => (hInt i hi).const_mul _
  have hL : AEStronglyMeasurable (fun x => (∑ i ∈ s, w i * z i x) ^ 2) μ := by
    have hh (i : I) (hi : i ∈ s) : AEStronglyMeasurable (fun x => w i * z i x) μ :=
      (hm i hi).const_mul _
    exact (Finset.aestronglyMeasurable_fun_sum s hh).pow 2
  have hp (x : Ω) := weighted_sq_sum s w (fun i => z i x) hw
  have hL' := (hR.const_mul (∑ i ∈ s, w i)).mono' hL (Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp x)
  refine ⟨hL', (integral_mono hL' (hR.const_mul _) hp).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i hi => (hInt i hi).const_mul _)]
  simp_rw [integral_const_mul]
  calc
    _ ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB i hi) (hw i hi)) hW
    _ = _ := by rw [← Finset.sum_mul]; ring

end Phi44.Proofs.Source
