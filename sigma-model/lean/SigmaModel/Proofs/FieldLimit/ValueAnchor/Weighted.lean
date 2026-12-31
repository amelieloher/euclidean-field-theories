module

public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Weighted direction estimates for FieldValueAnchor, L7954–L7957. -/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel.FieldValueAnchor

/-- A finite weighted sum of measurable variables has the absolute weight sum
as its moment cost. -/
theorem weighted_bound {Ω I E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (s : Finset I) (w : I → ℝ) (y : I → Ω → E) {D : ℝ} (hD : 0 ≤ D)
    (hy : ∀ i ∈ s, SpinLpLe ν p (y i) D) :
    SpinLpLe ν p (fun q => ∑ i ∈ s, w i • y i q)
      (D * ∑ i ∈ s, |w i|) := by
  have h := SpinLpLe.sum hp s (fun i => w i • y i) (fun i => |w i| * D)
    (fun i hi => (hy i hi).smul (w i)) (fun i _ => mul_nonneg (abs_nonneg _) hD)
  convert h using 1
  · funext q
    simp [Finset.sum_apply]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A mass-one convex combination of vectors in the closed unit ball. -/
theorem weighted_unit {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset I) (v : I → ℝ) (y : I → E)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hm : ∑ i ∈ s, v i = 1)
    (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) :
    ‖∑ i ∈ s, v i • y i‖ ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ s, ‖v i • y i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, v i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_of_nonneg (hv i hi)]
      simpa using mul_le_mul_of_nonneg_left (hy i hi) (hv i hi)
    _ = 1 := hm

/-- The variance identity bounds the length defect of a weighted average by
the individual defects and the squared distances to any reference vector. -/
theorem defect_le {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (v : I → ℝ) (y : I → E) (e : E)
    (hm : ∑ i ∈ s, v i = 1) :
    1 - ‖∑ i ∈ s, v i • y i‖ ^ 2 ≤
      ∑ i ∈ s, v i * (1 - ‖y i‖ ^ 2) + ∑ i ∈ s, v i * ‖y i - e‖ ^ 2 := by
  let a := ∑ i ∈ s, v i • y i
  have hinner : ∑ i ∈ s, v i * inner ℝ (y i) e = inner ℝ a e := by
    simp [a, sum_inner, real_inner_smul_left]
  have hsum : ∑ i ∈ s, v i * (1 - ‖y i‖ ^ 2) =
      1 - ∑ i ∈ s, v i * ‖y i‖ ^ 2 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hm]
  have hdist : ∑ i ∈ s, v i * ‖y i - e‖ ^ 2 =
      (∑ i ∈ s, v i * ‖y i‖ ^ 2) - 2 * inner ℝ a e + ‖e‖ ^ 2 := by
    calc
      _ = ∑ i ∈ s, (v i * ‖y i‖ ^ 2 - 2 * (v i * inner ℝ (y i) e) +
          v i * ‖e‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_sub_sq_real]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hinner, ← Finset.sum_mul, hm, one_mul]
  rw [hsum, hdist]
  change 1 - ‖a‖ ^ 2 ≤ _
  nlinarith [show 0 ≤ ‖a - e‖ ^ 2 by positivity, norm_sub_sq_real a e]

/-- The convex combination has a length-defect moment bounded by the
individual length defects and the squared reference distances. -/
theorem weighted_defect {Ω I E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : Measure Ω} {p : ℝ≥0}
    (hp : 1 ≤ p) (s : Finset I) (v : I → ℝ) (y : I → Ω → E) (e : Ω → E)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hm : ∑ i ∈ s, v i = 1)
    (hy : ∀ i ∈ s, ∀ q, ‖y i q‖ ≤ 1)
    (hym : ∀ i ∈ s, StronglyMeasurable (y i))
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hdef : ∀ i ∈ s, SpinLpLe ν p (fun q => 1 - ‖y i q‖ ^ 2) A)
    (hchord : ∀ i ∈ s, SpinLpLe ν (2*p) (y i - e) D) :
    SpinLpLe ν p (fun q => 1 - ‖∑ i ∈ s, v i • y i q‖ ^ 2) (A + D ^ 2) := by
  have hmass : ∑ i ∈ s, |v i| = 1 := by
    rw [← hm]
    exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (hv i hi)
  have hd := weighted_bound hp s v (fun i q => 1 - ‖y i q‖ ^ 2) hA hdef
  have hc := weighted_bound hp s v (fun i q => ‖y i q - e q‖ ^ 2)
    (sq_nonneg D) (fun i hi => (hchord i hi).norm_sq hD)
  rw [hmass, mul_one] at hd hc
  have h := hd.add hp hc hA (sq_nonneg D)
  have hmeas : StronglyMeasurable (fun q => ∑ i ∈ s, v i • y i q) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi => (hym i hi).const_smul _
  refine h.of_pointwise (by
    change StronglyMeasurable ((fun _ : Ω => (1 : ℝ)) -
      (fun q => ‖∑ i ∈ s, v i • y i q‖ ^ 2))
    exact stronglyMeasurable_const.sub (hmeas.norm.pow 2)) ?_
  intro q
  have he := weighted_unit s v (fun i => y i q) hv hm (fun i hi => hy i hi q)
  have hnonneg : 0 ≤ 1 - ‖∑ i ∈ s, v i • y i q‖ ^ 2 := by
    nlinarith [norm_nonneg (∑ i ∈ s, v i • y i q)]
  have hle := defect_le s v (fun i => y i q) (e q) hm
  rw [Real.norm_of_nonneg hnonneg]
  exact hle.trans (by simpa only [Pi.add_apply, smul_eq_mul, Real.norm_eq_abs] using (le_abs_self
    (∑ i ∈ s, v i * (1 - ‖y i q‖ ^ 2) + ∑ i ∈ s, v i * ‖y i q - e q‖ ^ 2)))

end SigmaModel.FieldValueAnchor
