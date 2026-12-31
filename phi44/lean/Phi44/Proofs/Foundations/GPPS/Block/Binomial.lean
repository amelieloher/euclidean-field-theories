module

public import Phi44.Proofs.Foundations.GPPS.Block.Entropy
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Stirling's formula on the magnetization lattice -/

open Filter Stirling
open scoped Topology

namespace Phi44.Proofs.GPPS.Block

private theorem factorial_stirling (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) = stirlingSeq n *
      (Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n) := by
  rw [stirlingSeq, div_mul_cancel₀ _ (by positivity)]

/-- The factor left after removing the exponential entropy cost. -/
@[expose] public noncomputable def stirlingPrefactor (k l : ℕ) : ℝ :=
  Real.sqrt (k + l : ℝ) * Real.sqrt (2 * (k + l : ℝ)) /
    (Real.sqrt (2 * k) * Real.sqrt (2 * l)) *
    (stirlingSeq (k + l) / (stirlingSeq k * stirlingSeq l))

/-- The normalized binomial coefficient at an interior magnetization. -/
private theorem binomial_stirling (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    Real.sqrt (k + l : ℝ) * ((k + l).choose k : ℝ) / (2 : ℝ) ^ (k + l) =
      stirlingPrefactor k l *
        Real.exp (-(k + l : ℝ) * entropy (((k : ℝ) - l) / (k + l : ℝ))) := by
  let n : ℕ := k + l
  let x : ℝ := ((k : ℝ) - l) / (n : ℝ)
  have hn : 0 < n := Nat.add_pos_left hk _
  have hx₁ : 1 + x = 2 * k / n := by
    dsimp [n, x]
    push_cast
    field_simp
    ring
  have hx₂ : 1 - x = 2 * l / n := by
    dsimp [n, x]
    push_cast
    field_simp
    ring
  have he : Real.exp ((n : ℝ) * entropy x) =
      (2 * k / (n : ℝ)) ^ k * (2 * l / (n : ℝ)) ^ l := by
    unfold entropy
    rw [hx₁, hx₂]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h : (n : ℝ) * ((2 * k / n * Real.log (2 * k / n) +
        2 * l / n * Real.log (2 * l / n)) / 2) =
        k * Real.log (2 * k / n) + l * Real.log (2 * l / n) := by
      field_simp
    rw [h, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have hc : ((k + l).choose k : ℝ) =
      (n.factorial : ℝ) / (k.factorial * (l.factorial : ℝ)) := by
    apply (eq_div_iff (by positivity)).2
    have hc' := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    rw [Nat.add_sub_cancel_left] at hc'
    exact_mod_cast (mul_assoc _ _ _).symm.trans hc'
  have hf : (2 : ℝ) ^ n * ((k : ℝ) / Real.exp 1) ^ k * ((l : ℝ) / Real.exp 1) ^ l =
      ((n : ℝ) / Real.exp 1) ^ n * ((2 * k / (n : ℝ)) ^ k * (2 * l / (n : ℝ)) ^ l) := by
    calc
      _ = ((2 : ℝ) * (k / Real.exp 1)) ^ k * ((2 : ℝ) * (l / Real.exp 1)) ^ l := by
        dsimp only [n]
        rw [pow_add, mul_pow, mul_pow]
        ring
      _ = ((n : ℝ) / Real.exp 1 * (2 * k / (n : ℝ))) ^ k *
          ((n : ℝ) / Real.exp 1 * (2 * l / (n : ℝ))) ^ l := by
        congr 2 <;> field_simp
      _ = _ := by
        rw [mul_pow, mul_pow, show n = k + l from rfl, pow_add]
        ring
  rw [hc]
  simp only [← Nat.cast_add]
  change Real.sqrt n * _ / (2 : ℝ) ^ n =
    stirlingPrefactor k l * Real.exp (-(n : ℝ) * entropy x)
  rw [neg_mul, Real.exp_neg, he, factorial_stirling n hn, factorial_stirling k hk,
    factorial_stirling l hl]
  simp only [stirlingPrefactor, ← Nat.cast_add, ← show k + l = n from rfl]
  have hkS : 0 < stirlingSeq k := by simpa [Nat.sub_add_cancel hk] using stirlingSeq'_pos (k - 1)
  have hlS : 0 < stirlingSeq l := by simpa [Nat.sub_add_cancel hl] using stirlingSeq'_pos (l - 1)
  field_simp
  dsimp only [n] at hf ⊢
  linear_combination hf.symm * stirlingSeq (k + l)

/-- The normalized binomial prefactor, including the two extreme configurations. -/
@[expose] public noncomputable def binomialPrefactor (k l : ℕ) : ℝ :=
  if k = 0 ∨ l = 0 then Real.sqrt (k + l : ℝ) else stirlingPrefactor k l

/-- Magnetization per site in a configuration with k plus and l minus spins. -/
@[expose] public noncomputable def magnetization (k l : ℕ) : ℝ :=
  ((k : ℝ) - l) / (k + l : ℝ)

public theorem abs_magnetization_le (k l : ℕ) : |magnetization k l| ≤ 1 := by
  rw [magnetization, abs_div, abs_of_nonneg (show 0 ≤ (k + l : ℝ) by positivity)]
  rcases Nat.eq_zero_or_pos (k + l) with hz | hp
  · have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    simp [hk, hl]
  · have h : 0 < (k + l : ℝ) := by exact_mod_cast hp
    rw [div_le_one h, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]

public theorem binomial_entropy (k l : ℕ) :
    Real.sqrt (k + l : ℝ) * ((k + l).choose k : ℝ) / (2 : ℝ) ^ (k + l) =
      binomialPrefactor k l * Real.exp (-(k + l : ℝ) * entropy (magnetization k l)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [binomialPrefactor]
    have hm : magnetization 0 l = -1 := by
      simp [magnetization, (Nat.cast_pos.mpr hl : (0 : ℝ) < l).ne']
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_add, mul_one,
      binomialPrefactor, true_or, ite_true, hm]
    have he : entropy (-1) = Real.log 2 := by norm_num [entropy]
    rw [he, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), div_eq_mul_inv]
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · have hm : magnetization k 0 = 1 := by
        simp [magnetization, (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne']
      simp only [add_zero, Nat.choose_self, Nat.cast_one, Nat.cast_zero, add_zero, mul_one,
        binomialPrefactor, or_true, ite_true, hm]
      have he : entropy 1 = Real.log 2 := by norm_num [entropy]
      rw [he, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), div_eq_mul_inv]
    · simpa only [binomialPrefactor, hk.ne', hl.ne', or_self, ite_false, magnetization]
        using binomial_stirling k l hk hl

private theorem prefactor_eq_sqrt (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    stirlingPrefactor k l =
      (Real.sqrt 2 / Real.sqrt (1 - magnetization k l ^ 2)) *
        (stirlingSeq (k + l) / (stirlingSeq k * stirlingSeq l)) := by
  have hn : 0 < (k + l : ℝ) := by positivity
  have h : 1 - magnetization k l ^ 2 = (2 * k) * (2 * l) / (k + l : ℝ) ^ 2 := by
    unfold magnetization
    field_simp
    ring
  rw [stirlingPrefactor, h,
    Real.sqrt_div (show 0 ≤ (2 * k : ℝ) * (2 * l) by positivity) ((k + l : ℝ) ^ 2),
    Real.sqrt_mul (show 0 ≤ (2 * k : ℝ) by positivity) (2 * l),
    Real.sqrt_sq hn.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (k + l)]
  congr 1
  field_simp
  rw [Real.sq_sqrt hn.le]

private theorem ratio_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ {k l : ℕ}, 0 < k → 0 < l →
    0 ≤ stirlingSeq (k + l) / (stirlingSeq k * stirlingSeq l) ∧
    stirlingSeq (k + l) / (stirlingSeq k * stirlingSeq l) ≤ C := by
  let C := stirlingSeq 1 / Real.pi
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro k l hk hl
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have hkS := sqrt_pi_le_stirlingSeq hk.ne'
  have hlS := sqrt_pi_le_stirlingSeq hl.ne'
  have hnS := sqrt_pi_le_stirlingSeq (Nat.add_pos_left hk l).ne'
  have hUp := stirlingSeq'_antitone (Nat.zero_le (k + l - 1))
  change stirlingSeq (k + l - 1 + 1) ≤ stirlingSeq 1 at hUp
  rw [Nat.sub_add_cancel (Nat.add_pos_left hk l)] at hUp
  have hb : Real.pi ≤ stirlingSeq k * stirlingSeq l := by
    rw [← Real.mul_self_sqrt Real.pi_pos.le]
    exact mul_le_mul hkS hlS hp.le (hp.le.trans hkS)
  refine ⟨div_nonneg (hp.le.trans hnS) (Real.pi_pos.le.trans hb), ?_⟩
  apply le_trans _ (le_max_right 1 C)
  exact (div_le_div_of_nonneg_right hUp (Real.pi_pos.le.trans hb)).trans
    (div_le_div_of_nonneg_left ((hp.le.trans hnS).trans hUp) Real.pi_pos hb)

public theorem binomialPrefactor_bounds :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ k l, 0 ≤ binomialPrefactor k l ∧
        binomialPrefactor k l ≤ C * Real.sqrt (k + l : ℝ)) ∧
      (∀ k l, 0 < k + l → |magnetization k l| ≤ 1 / 2 → binomialPrefactor k l ≤ 2 * C) := by
  obtain ⟨B, hB, hratio⟩ := ratio_bounds
  refine ⟨2 * B, by linarith, ?_, ?_⟩
  · intro k l
    by_cases hz : k = 0 ∨ l = 0
    · rw [binomialPrefactor, ite_eq_left hz]
      exact ⟨Real.sqrt_nonneg _, le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)⟩
    · push Not at hz
      have hk : 0 < k := Nat.pos_of_ne_zero hz.1
      have hl : 0 < l := Nat.pos_of_ne_zero hz.2
      obtain ⟨hr₀, hr⟩ := hratio hk hl
      rw [binomialPrefactor, ite_eq_right (not_or_intro hz.1 hz.2), stirlingPrefactor]
      refine ⟨mul_nonneg (by positivity) hr₀, ?_⟩
      have hden : 0 < Real.sqrt (2 * k) * Real.sqrt (2 * l) := by positivity
      have hprod : (k + l : ℝ) ≤ (2 * k) * (2 * l) := by
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
        have hkl := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hl')
        nlinarith
      have hs := Real.sqrt_le_sqrt hprod
      rw [Real.sqrt_mul (by positivity)] at hs
      have hq : Real.sqrt (k + l : ℝ) * Real.sqrt (2 * (k + l : ℝ)) /
          (Real.sqrt (2 * k) * Real.sqrt (2 * l)) ≤ Real.sqrt (2 * (k + l : ℝ)) := by
        rw [div_le_iff₀ hden, mul_comm _ (Real.sqrt (2 * (k + l : ℝ)))]
        exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      calc
        _ ≤ Real.sqrt (2 * (k + l : ℝ)) * B := mul_le_mul hq hr hr₀ (by positivity)
        _ ≤ _ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have ht : Real.sqrt 2 ≤ 2 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
          calc
            _ = Real.sqrt 2 * (B * Real.sqrt (k + l : ℝ)) := by ring
            _ ≤ 2 * (B * Real.sqrt (k + l : ℝ)) :=
              mul_le_mul_of_nonneg_right ht (by positivity)
            _ = _ := by ring
  · intro k l hn ht
    have hk : k ≠ 0 := by
      rintro rfl
      have hl : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
      norm_num [magnetization, hl] at ht
    have hl : l ≠ 0 := by
      rintro rfl
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      norm_num [magnetization, hk'] at ht
    obtain ⟨hr₀, hr⟩ := hratio (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hl)
    rw [binomialPrefactor, ite_eq_right (not_or_intro hk hl), prefactor_eq_sqrt k l
      (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hl)]
    have hs : magnetization k l ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hh : (1 / 2 : ℝ) ≤ Real.sqrt (1 - magnetization k l ^ 2) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hq : Real.sqrt 2 / Real.sqrt (1 - magnetization k l ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    calc
      _ ≤ 4 * B := mul_le_mul hq hr hr₀ (by positivity)
      _ = _ := by ring

public theorem tendsto_binomialPrefactor {k l : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hl : Tendsto l atTop atTop)
    (ht : Tendsto (fun n => magnetization (k n) (l n)) atTop (𝓝 0)) :
    Tendsto (fun n => binomialPrefactor (k n) (l n)) atTop
      (𝓝 (Real.sqrt 2 * (Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi)))) := by
  have hn : Tendsto (fun n => k n + l n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (k n) (l n)) hk
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have hr := (tendsto_stirlingSeq_sqrt_pi.comp hn).div
    ((tendsto_stirlingSeq_sqrt_pi.comp hk).mul (tendsto_stirlingSeq_sqrt_pi.comp hl))
    (mul_ne_zero hp.ne' hp.ne')
  have hq := (tendsto_const_nhds (x := Real.sqrt 2)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2)).sqrt (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, div_one] at hq
  apply (hq.mul hr).congr'
  filter_upwards [hk.eventually_ge_atTop 1, hl.eventually_ge_atTop 1] with n hk' hl'
  rw [binomialPrefactor, ite_eq_right (not_or_intro (Nat.ne_of_gt hk') (Nat.ne_of_gt hl')),
    prefactor_eq_sqrt _ _ hk' hl']
  rfl

end Phi44.Proofs.GPPS.Block
