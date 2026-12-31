module

public import Phi44.Statements.S8a.StepKernels
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Telescoping the covariance powers in Proposition 8.12

This is the pointwise identity underlying the averaged formula at paper line 2172.
-/

namespace Phi44.Proofs

/-- At mass zero, the decrease of each covariance power telescopes on a finite interval
of levels, before summation over lattice sites. -/
public theorem coef_sum_stepDecreaseZ4 (b : ℕ) [NeZero b] (ν : ℝ)
    (m n k : ℕ) (hmn : m ≤ n) (x y : Site) :
    ∑ j ∈ Finset.Ico m n, stepDecreaseZ4 b j ν 0 k x y =
      levelZeroCovZ4 b m ν 0 x y ^ k - levelZeroCovZ4 b n ν 0 x y ^ k := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    simp only [stepDecreaseZ4, mul_zero]
    ring

private theorem coef_far_step_bound {A a B r s : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hs : 0 < s) (hsB : s ≤ B) (hBr : B ≤ r) :
    A * (s ^ 2)⁻¹ * Real.exp (-a * r / s) ≤
      (A * (24 * (2 / a) ^ 4)) * (r ^ 4)⁻¹ * Real.exp (-a * r / (2 * B)) * s ^ 2 := by
  have hB := hs.trans_le hsB
  have hr := hB.trans_le hBr
  let z := a * r / (2 * s)
  have hz : 0 < z := by dsimp [z]; positivity
  have he : Real.exp (-z) ≤ 24 / z ^ 4 := by
    have hp := Real.pow_div_factorial_le_exp z hz.le 4
    norm_num at hp
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _),
      div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < z ^ 4), one_mul]
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).1 hp]
  have hze : Real.exp (-z) ≤ Real.exp (-a * r / (2 * B)) := by
    apply Real.exp_le_exp.mpr
    change -(a * r / (2 * s)) ≤ -a * r / (2 * B)
    rw [neg_mul, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  rw [show -a * r / s = -z + -z by dsimp [z]; ring, Real.exp_add, mul_assoc]
  calc
    A * ((s ^ 2)⁻¹ * (Real.exp (-z) * Real.exp (-z))) ≤
        A * ((s ^ 2)⁻¹ * ((24 / z ^ 4) * Real.exp (-a * r / (2 * B)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul he hze (Real.exp_nonneg _) (by positivity)) (by positivity)) hA
    _ = _ := by dsimp [z]; field_simp

/-- At separation at least the scale of level `n`, the total effect of levels below
`n` is exponentially small, as used in Proposition 8.12 at paper line 2170. -/
public theorem coef_far_covariance (h : StepKernels.onZ4.Stmt) (b : ℕ) [NeZero b]
    (hb : 3 ≤ b) (hodd : Odd b) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (n : ℕ) (ν : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      ∀ x y : Site, (b : ℝ) ^ n ≤ siteNorm (x - y) →
        |levelZeroCovZ4 b 0 ν 0 x y - levelZeroCovZ4 b n ν 0 x y| ≤
          C * (((b : ℝ) ^ n) ^ 2)⁻¹ *
            Real.exp (-c * siteNorm (x - y) / (b : ℝ) ^ n) := by
  obtain ⟨a, ha, A, hA, hk⟩ := h b hb hodd
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  let a' := a / b
  have ha' : 0 < a' := by dsimp [a']; positivity
  refine ⟨a' / 2, by positivity, A * (24 * (2 / a') ^ 4), by positivity, ?_⟩
  intro n ν hν x y hr
  let r := siteNorm (x - y)
  let B := (b : ℝ) ^ n
  let K := A * (24 * (2 / a') ^ 4)
  have hB : 0 < B := by dsimp [B]; positivity
  change B ≤ r at hr
  have hr0 := hB.trans_le hr
  have geom (l : ℕ) : ∑ j ∈ Finset.range l, ((b : ℝ) ^ j) ^ 2 ≤ ((b : ℝ) ^ l) ^ 2 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, show ((b : ℝ) ^ (l + 1)) ^ 2 =
        ((b : ℝ) ^ l) ^ 2 * (b : ℝ) ^ 2 by rw [pow_succ (b : ℝ) l, mul_pow]]
      have hb2 : (2 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
      calc
        (∑ j ∈ Finset.range l, ((b : ℝ) ^ j) ^ 2) + ((b : ℝ) ^ l) ^ 2 ≤ ((b : ℝ) ^ l) ^ 2 + ((b : ℝ) ^ l) ^ 2 := add_le_add_left ih _
        _ = ((b : ℝ) ^ l) ^ 2 * 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
  have hsum : ∑ j ∈ Finset.Ico 0 n, ((b : ℝ) ^ j) ^ 2 ≤ B ^ 2 := by
    simpa only [Nat.Ico_zero_eq_range] using geom n
  rw [← pow_one (levelZeroCovZ4 b 0 ν 0 x y),
    ← pow_one (levelZeroCovZ4 b n ν 0 x y), ← coef_sum_stepDecreaseZ4 b ν 0 n 1 (Nat.zero_le _) x y]
  calc
    |∑ j ∈ Finset.Ico 0 n, stepDecreaseZ4 b j ν 0 1 x y| ≤
        ∑ j ∈ Finset.Ico 0 n, |stepDecreaseZ4 b j ν 0 1 x y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico 0 n, K * (r ^ 4)⁻¹ * Real.exp (-a' * r / (2 * B)) * ((b : ℝ) ^ j) ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hs : (0 : ℝ) < (b : ℝ) ^ j := by positivity
      have hsB : (b : ℝ) ^ j ≤ B :=
        pow_le_pow_right₀ (by linarith) ((Finset.mem_Ico.1 hj).2.le)
      have hd := (hk j ν hν 0 ⟨le_rfl, by positivity⟩).2.2.2.2 1 (by simp) x y
      simp only [Nat.mul_one] at hd
      refine hd.trans ?_
      rw [show -a * r / (b : ℝ) ^ (j + 1) = -a' * r / (b : ℝ) ^ j by
        dsimp [a']; rw [pow_succ]; field_simp]
      exact coef_far_step_bound hA.le ha' hs hsB hr
    _ ≤ K * (r ^ 4)⁻¹ * Real.exp (-a' * r / (2 * B)) * B ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by dsimp [K]; positivity)
    _ ≤ K * (B ^ 2)⁻¹ * Real.exp (-(a' / 2) * r / B) := by
      have hp : (r ^ 4)⁻¹ ≤ (B ^ 4)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hB.le hr 4)
      have hK : 0 ≤ K := by dsimp [K]; positivity
      calc
        _ ≤ K * (B ^ 4)⁻¹ * Real.exp (-a' * r / (2 * B)) * B ^ 2 := by
          gcongr
        _ = _ := by
          rw [show -a' * r / (2 * B) = -(a' / 2) * r / B by ring]
          field_simp

end Phi44.Proofs
