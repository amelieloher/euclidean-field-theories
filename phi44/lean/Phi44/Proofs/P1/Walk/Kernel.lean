module

public import Phi44.Proofs.P1.Walk.Geometry
public import Phi44.Proofs.P1.Walk.Series
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The free walk kernel and its factorial tail estimates. -/

@[expose] public noncomputable section

open Set

namespace Phi44.Proofs.Walk

private theorem walkCount_next (k : ℕ) (x : Site) :
    walkCount (k + 1) x = ∑ d : Direction, walkCount k (x + step d) := by
  rw [sum_step_nat]
  rfl

theorem count_pos_dist {k : ℕ} {x : Site} (h : 0 < walkCount k x) :
    siteDistOne x 0 ≤ k := by
  induction k generalizing x with
  | zero =>
    have hx : x = 0 := by by_contra hn; simp [walkCount, hn] at h
    simp [hx, dist_self]
  | succ k ih =>
    rw [walkCount_next] at h
    obtain ⟨d, _, hd⟩ : ∃ d ∈ (Finset.univ : Finset Direction),
        0 < walkCount k (x + step d) := by
      by_contra! hnone
      have hh := Finset.sum_nonpos hnone
      omega
    have hu := ih hd
    have hv := dist_triangle x (x + step d) 0
    rw [dist_symm x (x + step d), show siteDistOne (x + step d) x = 1 from by
      simpa only [add_comm x, zero_add, dist_step] using dist_translation (step d) 0 x] at hv
    omega

theorem count_sum_le (k : ℕ) (s : Finset Site) : ∑ x ∈ s, walkCount k x ≤ 8 ^ k := by
  classical
  induction k generalizing s with
  | zero =>
    simp [walkCount]
    split <;> omega
  | succ k ih =>
    simp_rw [walkCount_next]
    rw [Finset.sum_comm, pow_succ]
    calc
      _ ≤ ∑ _ : Direction, 8 ^ k := by
        apply Finset.sum_le_sum
        intro d _
        let e : Site ↪ Site := ⟨fun x => x + step d, fun _ _ h => add_right_cancel h⟩
        exact (Finset.sum_map s e (walkCount k)).symm.le.trans (ih (s.map e))
      _ = _ := by simp [Direction, Nat.mul_comm]

private theorem count_le (k : ℕ) (x : Site) : walkCount k x ≤ 8 ^ k := by
  simpa using count_sum_le k {x}

/-- The generating function of all paths from the origin to a site. -/
def rawKernel (t : ℝ) (x : Site) : ℝ := generating (fun k => (walkCount k x : ℝ)) t

theorem summable_count_term (t : ℝ) (x : Site) :
    Summable fun k => term (walkCount k x : ℝ) t k :=
  summable_term (M := 1) (fun k => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]
      exact_mod_cast count_le k x) t

theorem rawKernel_zero (x : Site) : rawKernel 0 x = if x = 0 then 1 else 0 := by
  have h := generating_zero (a := fun k => (walkCount k x : ℝ)) (M := 1)
    (fun k => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]
      exact_mod_cast count_le k x)
  rw [rawKernel, h, walkCount]
  split <;> norm_num

theorem rawKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Site) : 0 ≤ rawKernel t x :=
  tsum_nonneg fun _ => mul_nonneg (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem rawKernel_deriv (t : ℝ) (x : Site) :
    HasDerivAt (fun s => rawKernel s x) (∑ d : Direction, rawKernel t (x + step d)) t := by
  have hd := generating_deriv (a := fun k => (walkCount k x : ℝ)) (M := 1)
    (fun k => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]
      exact_mod_cast count_le k x) t
  refine hd.congr_deriv ?_
  simp only [rawKernel, generating]
  rw [← Summable.tsum_finsetSum (fun d _ => summable_count_term t (x + step d))]
  congr 1
  funext k
  simp only [term, walkCount_next, Nat.cast_sum, Finset.mul_sum]

private theorem poisson_term (t : ℝ) (k : ℕ) (x : Site) :
    Real.exp (-(8 * t)) * (8 * t) ^ k / (k.factorial : ℝ) * ((walkCount k x : ℝ) / 8 ^ k) =
      Real.exp (-(8 * t)) * term (walkCount k x : ℝ) t k := by
  rw [term, mul_pow]
  have h : (8 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

theorem walkKernel_eq_raw (t : ℝ) (x : Site) :
    walkKernel t x = Real.exp (-(8 * t)) * rawKernel t x := by
  simp only [walkKernel, poisson_term, rawKernel, generating, tsum_mul_left]

theorem walkKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Site) : 0 ≤ walkKernel t x := by
  rw [walkKernel_eq_raw]
  exact mul_nonneg (Real.exp_pos _).le (rawKernel_nonneg ht x)

theorem walkKernel_continuous (x : Site) : Continuous (fun t => walkKernel t x) := by
  simp_rw [walkKernel_eq_raw]
  apply Continuous.mul (by fun_prop)
  exact continuous_iff_continuousAt.mpr fun t => (rawKernel_deriv t x).continuousAt

theorem walkKernel_deriv (t : ℝ) (x : Site) :
    HasDerivAt (fun s => walkKernel s x)
      ((∑ d : Direction, walkKernel t (x + step d)) - 8 * walkKernel t x) t := by
  simp_rw [walkKernel_eq_raw]
  simp only [← neg_mul]
  refine (((hasDerivAt_id t).const_mul (-8)).exp.mul (rawKernel_deriv t x)).congr_deriv ?_
  simp [Finset.mul_sum, neg_mul]
  ring

theorem expTail_summable {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Summable (fun k : ℕ => if n ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0) := by
  refine (Real.summable_pow_div_factorial (8 * t)).of_nonneg_of_le ?_ ?_
  · intro k
    split <;> positivity
  · intro k
    split
    · exact le_rfl
    · positivity

theorem rawKernel_le_tail {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    rawKernel t x ≤ expTail t (siteDistOne x 0) := by
  apply (summable_count_term t x).tsum_le_tsum _ (expTail_summable ht _)
  intro k
  by_cases hk : siteDistOne x 0 ≤ k
  · rw [ite_eq_left hk, term, mul_pow]
    have h : (walkCount k x : ℝ) ≤ 8 ^ k := by exact_mod_cast count_le k x
    calc
      _ ≤ t ^ k / (k.factorial : ℝ) * 8 ^ k := by gcongr
      _ = _ := by ring
  · rw [ite_eq_right hk]
    have hzero : walkCount k x = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hk (count_pos_dist h))
    simp [term, hzero]

private theorem walkKernel_sum_le {t : ℝ} (ht : 0 ≤ t) (s : Finset Site) :
    ∑ x ∈ s, walkKernel t x ≤ 1 := by
  simp only [walkKernel_eq_raw, ← Finset.mul_sum, rawKernel, generating]
  rw [← Summable.tsum_finsetSum (fun x _ => summable_count_term t x)]
  have hs : ∑' k, ∑ x ∈ s, term (walkCount k x : ℝ) t k ≤ Real.exp (8 * t) := by
    rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (8 * t)).tsum_eq]
    refine (summable_sum (s := s) (fun x _ => summable_count_term t x)).tsum_le_tsum
      (fun k => ?_) (Real.summable_pow_div_factorial _)
    simp only [term, ← Finset.mul_sum, mul_pow]
    have h : (∑ x ∈ s, (walkCount k x : ℝ)) ≤ 8 ^ k := by exact_mod_cast count_sum_le k s
    calc
      _ ≤ t ^ k / (k.factorial : ℝ) * 8 ^ k := by gcongr
      _ = _ := by ring
  calc
    _ ≤ Real.exp (-(8 * t)) * Real.exp (8 * t) :=
      mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem walkKernel_summable {t : ℝ} (ht : 0 ≤ t) : Summable (walkKernel t) :=
  summable_of_sum_le (fun _ => walkKernel_nonneg ht _) (walkKernel_sum_le ht)

theorem walkKernel_tsum_le {t : ℝ} (ht : 0 ≤ t) : ∑' x, walkKernel t x ≤ 1 :=
  (walkKernel_summable ht).tsum_le_of_sum_le (walkKernel_sum_le ht)

end Phi44.Proofs.Walk
