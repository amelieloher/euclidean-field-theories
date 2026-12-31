module

public import SigmaModel.Proofs.Exp.TailTerms.Counting
public import SigmaModel.Proofs.Exp.TailTerms.Regroup

/-!
# Rootwise series bounds and finite rotation jets (L1640)
-/

public section

namespace SigmaModel.ExpTail

open Classical LocDerivative

variable {G E D : Type}

private theorem root_series_abs (a : D → ℝ) (_ha : ∀ d, 0 ≤ a d) (hs : Summable a)
    (C : E → D → ℝ) (hC : ∀ e d, |C e d| ≤ a d) (e : E) :
    Summable fun d => |C e d| :=
  hs.of_nonneg_of_le (fun _ => abs_nonneg _) (hC e)

theorem budget_series_abs (roots : Finset G → Finset E) (key : E → D → Finset G)
    (a : D → ℝ) (ha : ∀ d, 0 ≤ a d) (hs : Summable a)
    (o : G) (P : Finset G) (R : Finset E) (C : E → D → ℝ)
    (hC : ∀ e d, |C e d| ≤ a d)
    (hkey : ∀ e d, C e d ≠ 0 → e ∈ roots P ∧ key e d = P ∧ o ∈ P) :
    ∑ e ∈ R, ∑' d, |C e d| ≤ pairBudget roots key a o P := by
  have hzero (e : E) (he : e ∉ roots P) : ∑' d, |C e d| = 0 := by
    refine (tsum_congr fun d => ?_).trans tsum_zero
    have hh : C e d = 0 := by by_contra hn; exact he (hkey e d hn).1
    simp [hh]
  have hle (e : E) :
      (∑' d, |C e d|) ≤ ∑' d, if key e d = P ∧ o ∈ P then a d else 0 := by
    refine (root_series_abs a ha hs C hC e).tsum_le_tsum (fun d => ?_)
      (summable_keyed key a ha hs e o P)
    split_ifs with h
    · exact hC e d
    · have hh : C e d = 0 := by by_contra hn; exact h (hkey e d hn).2
      simp [hh]
  calc
    _ = ∑ e ∈ R.filter (· ∈ roots P), ∑' d, |C e d| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs
      · rfl
      · exact hzero e ‹_›
    _ ≤ ∑ e ∈ roots P, ∑' d, |C e d| :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.mp he).2)
        (fun _ _ _ => tsum_nonneg fun _ => abs_nonneg _)
    _ ≤ _ := Finset.sum_le_sum fun e _ => hle e

private theorem inner_bound {H : Type} [AddCommGroup H] {n : ℕ} (T : Periods H)
    (V : Config H n) (e f : EdgeOf H) :
    |inner ℝ (T.diff V e) (T.diff V f)| ≤ 4 := by
  have h (e : EdgeOf H) : ‖T.diff V e‖ ≤ 2 := by
    unfold Periods.diff
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (by
    have hh := mul_le_mul (h e) (h f) (norm_nonneg (T.diff V f)) (by norm_num : (0:ℝ) ≤ 2)
    norm_num at hh
    exact hh)

theorem series_value {H : Type} [AddCommGroup H] {n : ℕ} (T : Periods H)
    (V : Config H n) (a : D → ℝ) (ha : ∀ d, 0 ≤ a d) (hs : Summable a)
    (R : Finset E) (C : E → D → ℝ) (hC : ∀ e d, |C e d| ≤ a d)
    (k : E → D → EdgeOf H × EdgeOf H) :
    |∑ e ∈ R, ∑' d, C e d * inner ℝ (T.diff V (k e d).1) (T.diff V (k e d).2)| ≤
      4 * ∑ e ∈ R, ∑' d, |C e d| := by
  rw [← Real.norm_eq_abs]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hr := root_series_abs a ha hs C hC e
  have hh (d : D) : ‖C e d * inner ℝ (T.diff V (k e d).1) (T.diff V (k e d).2)‖ ≤
      4*|C e d| := by
    rw [Real.norm_eq_abs,abs_mul,mul_comm 4]
    exact mul_le_mul_of_nonneg_left (inner_bound T V _ _) (abs_nonneg _)
  have hsum := (hr.mul_left 4).of_nonneg_of_le (fun _ => norm_nonneg _) hh
  apply (norm_tsum_le_tsum_norm hsum).trans
  rw [← tsum_mul_left]
  exact hsum.tsum_le_tsum hh (hr.mul_left 4)

private theorem innerSeries_eq {H : Type} [AddCommGroup H] {n : ℕ} (T : Periods H)
    (a : D → ℝ) (ha : ∀ d, 0 ≤ a d) (hs : Summable a)
    (R : Finset E) (C : E → D → ℝ) (hC : ∀ e d, |C e d| ≤ a d)
    (k : E → D → EdgeOf H × EdgeOf H) (K : Finset (EdgeOf H × EdgeOf H))
    (hkey : ∀ e ∈ R, ∀ d, k e d ∉ K → C e d = 0) (V : Config H n) :
    (∑ e ∈ R, ∑' d, C e d * inner ℝ (T.diff V (k e d).1) (T.diff V (k e d).2)) =
      ∑ e ∈ R, ∑ p ∈ K, fibreCoeff (k e) (C e) p * inner ℝ (T.diff V p.1) (T.diff V p.2) := by
  apply Finset.sum_congr rfl
  intro e he
  exact regroup_coeff K (k e) (C e) (root_series_abs a ha hs C hC e)
    (hkey e he) (fun p => inner ℝ (T.diff V p.1) (T.diff V p.2))

theorem innerSeries_jet {H : Type} [AddCommGroup H] {n : ℕ} (T : Periods H)
    (a : D → ℝ) (ha : ∀ d, 0 ≤ a d) (hs : Summable a)
    (R : Finset E) (C : E → D → ℝ) (hC : ∀ e d, |C e d| ≤ a d)
    (k : E → D → EdgeOf H × EdgeOf H) (K : Finset (EdgeOf H × EdgeOf H))
    (hkey : ∀ e ∈ R, ∀ d, k e d ∉ K → C e d = 0) (V : Config H n)
    {u : ℝ} (hu : 0 ≤ u) (hu' : 8*u ≤ 1) {r : ℕ} (hr : r ≤ 8) :
    JetAt r u (fun V => ∑ e ∈ R, ∑' d, C e d *
      inner ℝ (T.diff V (k e d).1) (T.diff V (k e d).2)) V
      (4096 * ∑ e ∈ R, ∑' d, |C e d|) := by
  have he := innerSeries_eq (n := n) T a ha hs R C hC k K hkey
  simp_rw [he]
  constructor
  · intro m A
    exact (ContDiff.sum (fun e _ => finite_inner_smooth T A V K
      (fibreCoeff (k e) (C e)))).contDiffAt.of_le (by simp)
  · intro m hm A hA
    have h (e : E) := finite_inner_jet T A V K (fibreCoeff (k e) (C e))
      hu hu' (hm.trans hr) hA
    have hsum := JetBound.sum (s := R) (fun e _ => h e)
      (fun e _ => finite_inner_smooth T A V K (fibreCoeff (k e) (C e)))
    have hcoef (e : E) := fibre_abs_sum K (k e) (C e) (root_series_abs a ha hs C hC e)
    have hb : ‖iteratedFDeriv ℝ m (fun z => ∑ e ∈ R, ∑ p ∈ K, fibreCoeff (k e) (C e) p *
      inner ℝ (T.diff (rotateSpins A z V) p.1) (T.diff (rotateSpins A z V) p.2)) 0‖ ≤
      4096 * ∑ e ∈ R, ∑' d, |C e d| := by
      have hh := hsum m (hm.trans hr)
      simp only [one_pow,mul_one] at hh
      exact hh.trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (hcoef e) (by norm_num))
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hb
    calc
      _ ≤ ∏ _ : Fin m, (1:ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact norm_nonneg _
        · intro i _
          apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
          intro j
          by_cases hj : j = i <;> simp [hj]
      _ = 1 := by simp

end SigmaModel.ExpTail
