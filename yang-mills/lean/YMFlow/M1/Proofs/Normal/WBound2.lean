module

public import YMFlow.M1.Proofs.Normal.WBound
import YMFlow.Lib.Torus.Torus13

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M1.Normal

open YMFlow

theorem curl_quad_pair (n : ℕ) (k : Dir → ℝ) :
    Kern.quad curlKern (tfs k vv Real.cos n) = curlSq (tfs k vv Real.cos n) ∧
      Kern.quad curlKern (tfs k vv Real.sin n) = curlSq (tfs k vv Real.sin n) :=
  ⟨curlKern_quad _, curlKern_quad _⟩

/-- The two-sided bound of the pair of quadratic forms in the limit. -/
theorem key_ineq (Y : Kern) (hT : Y.TransInv) (hS : ∀ i i', Summable fun z => |Y (0, i) (z, i')|)
    (c C : ℝ) (hq : ∀ A : Link ℤ →₀ ℝ, c * curlSq A ≤ Y.quad A ∧ Y.quad A ≤ C * curlSq A)
    (t : ℝ) :
    c * (8 * (2 - 2 * Real.cos t)) ≤ ∑ i, ∑ i', vv i * vv i' * (Y.symbolK (kt t) i i').re ∧
      ∑ i, ∑ i', vv i * vv i' * (Y.symbolK (kt t) i i').re ≤ C * (8 * (2 - 2 * Real.cos t)) := by
  have h0 := tendsto_quad_pair curlKern curlKern_transInv curl_row_summable (kt t) vv
  have hY := tendsto_quad_pair Y hT hS (kt t) vv
  have hsym : ∀ i i', curlKern.symbolK (kt t) i i' = symbolK0 (kt t) i i' :=
    fun i i' => Lib.Torus.symbolK_curl_eq _ i i'
  simp only [hsym, Q0_eq] at h0
  have hc : ∀ n : ℕ, c * ((Kern.quad curlKern (tfs (kt t) vv Real.cos n) +
      Kern.quad curlKern (tfs (kt t) vv Real.sin n)) / (n : ℝ) ^ 4) ≤
      (Kern.quad Y (tfs (kt t) vv Real.cos n) + Kern.quad Y (tfs (kt t) vv Real.sin n)) /
        (n : ℝ) ^ 4 := fun n => by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [(curl_quad_pair n (kt t)).1, (curl_quad_pair n (kt t)).2, mul_add]
    exact add_le_add (hq _).1 (hq _).1
  have hC : ∀ n : ℕ, (Kern.quad Y (tfs (kt t) vv Real.cos n) +
      Kern.quad Y (tfs (kt t) vv Real.sin n)) / (n : ℝ) ^ 4 ≤
      C * ((Kern.quad curlKern (tfs (kt t) vv Real.cos n) +
      Kern.quad curlKern (tfs (kt t) vv Real.sin n)) / (n : ℝ) ^ 4) := fun n => by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [(curl_quad_pair n (kt t)).1, (curl_quad_pair n (kt t)).2, mul_add]
    exact add_le_add (hq _).2 (hq _).2
  exact ⟨le_of_tendsto_of_tendsto' (h0.const_mul c) hY hc,
    le_of_tendsto_of_tendsto' hY (h0.const_mul C) hC⟩

theorem sym_diff (Y : Kern) (M : ℝ)
    (hs : ∀ k : Dir → ℝ, mnorm (Y.symbolK k - symbolK0 k) ≤ M * ‖k‖ ^ 3) (t : ℝ) (ht : 0 < t) :
    |∑ i, ∑ i', vv i * vv i' * (Y.symbolK (kt t) i i').re - 8 * (2 - 2 * Real.cos t)| ≤
      4 * (M * t ^ 3) := by
  have h1 := diff_bound _ _ (hs (kt t))
  have hk : ‖kt t‖ = t := by
    unfold kt
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos ht]
  rw [hk] at h1
  rw [← Q0_eq t]
  convert h1 using 2
  simp only [← Finset.sum_sub_distrib, Matrix.sub_apply, Complex.sub_re]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

theorem le_one_le (Y : Kern) (hT : Y.TransInv)
    (hS : ∀ i i', Summable fun z => |Y (0, i) (z, i')|)
    (c C M : ℝ) (hq : ∀ A : Link ℤ →₀ ℝ, c * curlSq A ≤ Y.quad A ∧ Y.quad A ≤ C * curlSq A)
    (hs : ∀ k : Dir → ℝ, mnorm (Y.symbolK k - symbolK0 k) ≤ M * ‖k‖ ^ 3) : c ≤ 1 ∧ 1 ≤ C := by
  have hk := fun t => key_ineq Y hT hS c C hq t
  have hd := fun t (ht : 0 < t) => abs_le.1 (sym_diff Y M hs t ht)
  have hpi : 0 < Real.pi ^ 2 := by positivity
  constructor
  · by_contra hc
    push Not at hc
    have := small_aux ((c - 1) * 32 / Real.pi ^ 2) (4 * M) fun t ht0 ht1 => by
      have h1 := (hk t).1
      have h2 := (hd t ht0).2
      have h3 := Q0_ge t ht0 ht1
      have h4 : (c - 1) * (32 * t ^ 2 / Real.pi ^ 2) ≤ (c - 1) * (8 * (2 - 2 * Real.cos t)) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      have h5 : (c - 1) * (32 * t ^ 2 / Real.pi ^ 2) = (c - 1) * 32 / Real.pi ^ 2 * t ^ 2 := by
        ring
      nlinarith
    have h6 : 0 < (c - 1) * 32 / Real.pi ^ 2 := by positivity
    linarith
  · by_contra hc
    push Not at hc
    have := small_aux ((1 - C) * 32 / Real.pi ^ 2) (4 * M) fun t ht0 ht1 => by
      have h1 := (hk t).2
      have h2 := (hd t ht0).1
      have h3 := Q0_ge t ht0 ht1
      have h4 : (1 - C) * (32 * t ^ 2 / Real.pi ^ 2) ≤ (1 - C) * (8 * (2 - 2 * Real.cos t)) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      have h5 : (1 - C) * (32 * t ^ 2 / Real.pi ^ 2) = (1 - C) * 32 / Real.pi ^ 2 * t ^ 2 := by
        ring
      nlinarith
    have h6 : 0 < (1 - C) * 32 / Real.pi ^ 2 := by
      have : 0 < 1 - C := by linarith
      positivity
    linarith

end YMFlow.M1.Normal
