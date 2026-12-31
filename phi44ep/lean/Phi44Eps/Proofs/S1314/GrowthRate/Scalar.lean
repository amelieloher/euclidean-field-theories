module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive

/-!
# Almost additive sequences, and the integral of a rate

Paper `paper/phi44eps.tex`, lines 5281–5289: a function with `|f(s + s') - f(s) - f(s')| ≤ C` differs from a linear one by at most `C`. It is needed here at the integers only, where it follows from Fekete's lemma
for `f + C` and `C - f`. The last lemma is the integration of a rate in Step 2 (lines 5291–5296).
-/

public section

open Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.GrowthRate

private theorem tendsto_const_div (a : ℝ) : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat a

/-- Fekete's lemma for `f + C`, if `f(n) ≥ a n - A`. -/
private theorem exists_lim {f : ℕ → ℝ} {C A a : ℝ} (h : ∀ m n, f (m + n) ≤ f m + f n + C) (hA : ∀ n : ℕ, a * n - A ≤ f n) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L) ∧ ∀ n : ℕ, L * n ≤ f n + C := by
  have hs : Subadditive fun n => f n + C := fun m n => by linarith [h m n]
  have hC : 0 ≤ f 0 + C := by linarith [h 0 0, congrArg f (add_zero 0)]
  have hb : BddBelow (range fun n : ℕ => (f n + C) / n) := by
    refine ⟨-|a| - |A| - |C|, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, div_zero]
      linarith [abs_nonneg a, abs_nonneg A, abs_nonneg C]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      change _ ≤ (f n + C) / n
      rw [le_div_iff₀ (one_pos.trans_le hn1)]
      nlinarith [hA n, neg_abs_le a, le_abs_self A, neg_abs_le C, abs_nonneg A, abs_nonneg C]
  refine ⟨hs.lim, ?_, fun n => ?_⟩
  · have h1 := (hs.tendsto_lim hb).sub (tendsto_const_div C)
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    rw [← sub_div, add_sub_cancel_right]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hC
    · have h2 := hs.lim_le_div hb hn.ne'
      exact (le_div_iff₀ (by exact_mod_cast hn)).1 h2

/-- An almost additive sequence between `n` and `2n` differs from a linear one by a bounded number (line 5285). -/
theorem exists_slope {f : ℕ → ℝ} {C A : ℝ} (h : ∀ m n, |f (m + n) - f m - f n| ≤ C) (hA : ∀ n : ℕ, (n : ℝ) - A ≤ f n ∧ f n ≤ 2 * n + A) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ n : ℕ, |f n - L * n| ≤ C := by
  obtain ⟨L, h1, h2⟩ := exists_lim (f := f) (C := C) (A := A) (a := 1) (fun m n => by linarith [(abs_le.1 (h m n)).2]) fun n => by linarith [(hA n).1]
  obtain ⟨L', h3, h4⟩ := exists_lim (f := fun n => -f n) (C := C) (A := A) (a := -2) (fun m n => by linarith [(abs_le.1 (h m n)).1]) fun n => by linarith [(hA n).2]
  have e : L' = -L := by
    refine tendsto_nhds_unique h3 (h1.neg.congr fun n => ?_)
    exact (neg_div _ _).symm
  subst e
  refine ⟨L, ?_, fun n => abs_le.2 ⟨by linarith [h2 n], by linarith [h4 n]⟩⟩
  have h5 : Tendsto (fun n : ℕ => 1 - A / (n : ℝ)) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub (tendsto_const_div A)
  rw [sub_zero] at h5
  refine le_of_tendsto_of_tendsto h5 h1 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']
  linarith [(hA n).1]

/-- Two slopes of one sequence. -/
theorem slope_close {f : ℕ → ℝ} {L a C B e : ℝ} (h1 : ∀ n : ℕ, |f n - L * n| ≤ C) (h2 : ∀ n : ℕ, |f n - a * n| ≤ B + e * n) : |L - a| ≤ e := by
  have h5 : Tendsto (fun n : ℕ => e + (C + B) / (n : ℝ)) atTop (𝓝 (e + 0)) := tendsto_const_nhds.add (tendsto_const_div (C + B))
  rw [add_zero] at h5
  refine ge_of_tendsto h5 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : |L - a| * n = |(f n - a * n) - (f n - L * n)| := by
    rw [← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]
    congr 1
    ring
  have h3 : |L - a| * n ≤ (e + (C + B) / n) * n := by
    rw [e1, add_mul, div_mul_cancel₀ _ hn0.ne']
    linarith [abs_sub (f n - a * n) (f n - L * n), h1 n, h2 n]
  exact le_of_mul_le_mul_right h3 hn0

private theorem rate_le {u D : ℝ → ℝ} {k A B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (D t) t)
    (h : ∀ t ∈ Icc 0 T, D t ≤ k + A + B * Real.exp (-t)) : u T - u 0 ≤ k * T + A * T + B := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => u t - (k + A) * t + B * Real.exp (-t)) (D t - (k + A) * 1 + B * (Real.exp (-t) * -1)) t := fun t ht =>
    ((hu t ht).sub ((hasDerivAt_id t).const_mul (k + A))).add (((hasDerivAt_neg t).exp).const_mul B)
  have hm : AntitoneOn (fun t => u t - (k + A) * t + B * Real.exp (-t)) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht
      exact (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
      linarith [h t (Ioo_subset_Icc_self ht)]
  have h1 := hm (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one] at h1
  linarith [mul_nonneg hB (Real.exp_pos (-T)).le]

/-- The integral of a rate `k + O(A + B e^{-t})`. -/
theorem abs_rate_le {u D : ℝ → ℝ} {k A B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (D t) t)
    (h : ∀ t ∈ Icc 0 T, |D t - k| ≤ A + B * Real.exp (-t)) : |u T - u 0 - k * T| ≤ A * T + B := by
  have h1 := rate_le (k := k) (A := A) hB hT hu fun t ht => by linarith [(abs_le.1 (h t ht)).2]
  have h2 := rate_le (u := fun t => -u t) (D := fun t => -D t) (k := -k) (A := A) hB hT (fun t ht => (hu t ht).neg) fun t ht => by linarith [(abs_le.1 (h t ht)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Phi44Eps.Proofs.GrowthRate
