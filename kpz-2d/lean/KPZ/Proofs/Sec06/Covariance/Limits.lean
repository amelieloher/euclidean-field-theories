module

public import KPZ.Defs.WeakExpansion
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Ring.Basic

/-! Recovering the expansion coefficients by successive limits,
Step 2 of the proof of Lemma 6.10. -/

open Filter MeasureTheory Finset
open scoped Topology BigOperators

namespace KPZ.CovarianceExpansion

private theorem split_polynomial (k j : ℕ) (hj : j ≤ k) (s : ℝ) (A : ℕ → ℝ) :
    expansionPolynomial k s A =
      (∑ i ∈ range j, s ^ i * A i) + s ^ j * ∑ i ∈ Icc j k, s ^ (i - j) * A i := by
  have he : range (k + 1) = range j ∪ Icc j k := by
    ext i
    simp only [mem_range, mem_union, mem_Icc]
    omega
  have hd : Disjoint (range j) (Icc j k) := Finset.disjoint_left.mpr fun i hi hi' =>
    (not_lt_of_ge (mem_Icc.mp hi').1) (mem_range.mp hi)
  rw [expansionPolynomial, he, sum_union hd, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [smul_eq_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (mem_Icc.mp hi).1]

/-- Every coefficient is the positive weak-coupling limit of the remainder
normalised by its own power, along any sequence where the expansion holds. -/
public theorem coefficient_limit {ι : Type} {L : Filter ι} {k j : ℕ}
    (hj : j ≤ k) {u X : ι → ℝ} (A : ℕ → ℝ) {C : ℝ}
    (hu : Tendsto u L (𝓝 0)) (hpos : ∀ᶠ i in L, 0 < u i)
    (hX : ∀ᶠ i in L, |X i - expansionPolynomial k (u i) A| ≤ C * u i ^ (k + 1)) :
    Tendsto (fun v => (X v - ∑ i ∈ range j, u v ^ i * A i) / u v ^ j) L (𝓝 (A j)) := by
  let R (v : ι) := (X v - ∑ i ∈ range j, u v ^ i * A i) / u v ^ j
  let T (s : ℝ) := ∑ i ∈ Icc j k, s ^ (i - j) * A i
  have hT : Continuous T := by
    exact continuous_finsetSum _ (fun i _ => (continuous_id.pow _).mul_const _)
  have he : T 0 = A j := by
    unfold T
    rw [sum_eq_single j]
    · simp
    · intro i hi hij
      have hh : 0 < i - j := Nat.sub_pos_of_lt ((mem_Icc.mp hi).1.lt_of_ne (Ne.symm hij))
      rw [zero_pow hh.ne', zero_mul]
    · exact fun h => (h (mem_Icc.mpr ⟨le_rfl, hj⟩)).elim
  have hlimT : Tendsto (T ∘ u) L (𝓝 (A j)) := he ▸ (hT.tendsto 0).comp hu
  have hlim : Tendsto (fun v => C * u v ^ (k + 1 - j)) L (𝓝 0) := by
    have hh : 0 < k + 1 - j := by omega
    simpa only [zero_pow hh.ne', mul_zero] using (hu.pow (k + 1 - j)).const_mul C
  have hlimR : Tendsto (fun v => R v - T (u v)) L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hpos, hX] with v hv hXv
    have hp : 0 < u v ^ j := pow_pos hv _
    rw [Real.norm_eq_abs]
    have hsplit := split_polynomial k j hj (u v) A
    have heq : R v - T (u v) = (X v - expansionPolynomial k (u v) A) / u v ^ j := by
      dsimp only [R]
      rw [hsplit]
      change _ / (u v ^ j) - T (u v) = (X v - (_ + u v ^ j * T (u v))) / u v ^ j
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hXv.trans_eq (by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hj.trans (Nat.le_succ k))])
  have H := hlimR.add hlimT
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at H
  exact H

/-- Coefficients recovered from a fixed sequence of measurable observables are
measurable, even when the intermediate choices of units vary with position. -/
public theorem measurable_coefficients {E : Type} [MeasurableSpace E]
    (k : ℕ) (u : ℕ → ℝ) (X : ℕ → E → ℝ) (A : ℕ → E → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hpos : ∀ᶠ i in atTop, 0 < u i)
    (hXm : ∀ i, Measurable (X i))
    (hX : ∀ x, ∃ C : ℝ,
      ∀ᶠ i in atTop, |X i x - expansionPolynomial k (u i) (fun j => A j x)| ≤ C * u i ^ (k + 1)) :
    ∀ j ≤ k, Measurable (A j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let R (v : ℕ) (x : E) := (X v x - ∑ i ∈ range j, u v ^ i * A i x) / u v ^ j
    have hRm (v : ℕ) : Measurable (R v) := by
      apply Measurable.div_const
      apply (hXm _).sub
      exact Finset.measurable_sum _ fun i hi =>
        (ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hj)).const_mul _
    refine measurable_of_tendsto_metrizable hRm (tendsto_pi_nhds.mpr fun x => ?_)
    obtain ⟨C, hCx⟩ := hX x
    exact coefficient_limit hj (fun i => A i x) hu hpos hCx

end KPZ.CovarianceExpansion
