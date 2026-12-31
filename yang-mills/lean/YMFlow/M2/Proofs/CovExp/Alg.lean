module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# x.covexp, helper: the algebra of the expansions

The product of two expansions in `x = β_m⁻¹` cut at the order `n` (`conv`), the expansion of
`x⁻²(E[FF'] - E[F]E[F'])` (05:23-27), and the uniqueness of the coefficients of an expansion which
holds for arbitrarily small `x`.
-/

@[expose] public section

open Finset Filter Topology

namespace YMFlow.M2.Proofs.CovExp

/-- The coefficient of `x^k` in `(Σ_{i ≤ n} f_i x^i)(Σ_{j ≤ n} g_j x^j)`. -/
noncomputable def conv (n : ℕ) (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), if i + j = k then f i * g j else 0

theorem abs_sum_pow_le (n : ℕ) (f : ℕ → ℝ) {x B : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hf : ∀ i ≤ n, |f i| ≤ B) : |∑ i ∈ range (n + 1), f i * x ^ i| ≤ (n + 1) * B := by
  have h : ∀ i ∈ range (n + 1), |f i * x ^ i| ≤ B := fun i hi => by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0 hx1)).trans
      (hf i (Nat.lt_succ_iff.1 (mem_range.1 hi)))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_))
  simp

/-- The product of two expansions, cut at the order `n`. -/
theorem trunc_mul (n : ℕ) (f g : ℕ → ℝ) {x B B' : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hf : ∀ i ≤ n, |f i| ≤ B) (hg : ∀ i ≤ n, |g i| ≤ B') :
    |(∑ i ∈ range (n + 1), f i * x ^ i) * (∑ j ∈ range (n + 1), g j * x ^ j) -
        ∑ k ∈ range (n + 1), conv n f g k * x ^ k| ≤ (n + 1) * ((n + 1) * (B * B')) * x ^ (n + 1) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf 0 (Nat.zero_le _))
  have hB' : 0 ≤ B' := (abs_nonneg _).trans (hg 0 (Nat.zero_le _))
  have e1 : ∑ k ∈ range (n + 1), conv n f g k * x ^ k = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      if i + j < n + 1 then f i * g j * x ^ (i + j) else 0 := by
    simp only [conv, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_range]
  rw [e1, sum_mul_sum, ← sum_sub_distrib]
  have h : ∀ i ∈ range (n + 1), ∀ j ∈ range (n + 1),
      |f i * x ^ i * (g j * x ^ j) - if i + j < n + 1 then f i * g j * x ^ (i + j) else 0| ≤
        B * B' * x ^ (n + 1) := by
    intro i hi j hj
    have hfg : |f i * g j| ≤ B * B' := by
      rw [abs_mul]
      exact mul_le_mul (hf i (Nat.lt_succ_iff.1 (mem_range.1 hi)))
        (hg j (Nat.lt_succ_iff.1 (mem_range.1 hj))) (abs_nonneg _) hB
    split_ifs with hij
    · rw [show f i * x ^ i * (g j * x ^ j) - f i * g j * x ^ (i + j) = 0 by rw [pow_add]; ring, abs_zero]
      positivity
    · rw [sub_zero, show f i * x ^ i * (g j * x ^ j) = f i * g j * x ^ (i + j) by rw [pow_add]; ring,
        abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
      exact mul_le_mul hfg (pow_le_pow_of_le_one hx0 hx1 (not_lt.1 hij)) (by positivity) (by positivity)
  have h2 : ∀ i ∈ range (n + 1), |∑ j ∈ range (n + 1), f i * x ^ i * (g j * x ^ j) -
      ∑ j ∈ range (n + 1), if i + j < n + 1 then f i * g j * x ^ (i + j) else 0| ≤
        (n + 1) * (B * B' * x ^ (n + 1)) := by
    intro i hi
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (h i hi)).trans (le_of_eq ?_))
    simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_))
  simp only [card_range, nsmul_eq_mul]
  push_cast
  ring

theorem conv_zero (n : ℕ) (f g : ℕ → ℝ) (hf : f 0 = 0) : conv n f g 0 = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [show i = 0 by omega, hf, zero_mul]
  · rfl

theorem conv_one (n : ℕ) (f g : ℕ → ℝ) (hf : f 0 = 0) (hg : g 0 = 0) : conv n f g 1 = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, hf, zero_mul]
    · rw [show j = 0 by omega, hg, mul_zero]
  · rfl

theorem conv_two (n : ℕ) (hn : 1 ≤ n) (f g : ℕ → ℝ) (hf : f 0 = 0) (hg : g 0 = 0) :
    conv n f g 2 = f 1 * g 1 := by
  have h1 : 1 ∈ range (n + 1) := mem_range.2 (by omega)
  unfold conv
  rw [sum_eq_single_of_mem 1 h1, sum_eq_single_of_mem 1 h1, if_pos rfl]
  · intro j _ hj
    rw [if_neg (by omega)]
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, hf, zero_mul]
      · rw [show j = 0 by omega, hg, mul_zero]
    · rfl

/-- The convolutions of convergent coefficients converge. -/
theorem tendsto_conv (n : ℕ) (f g : ℕ → ℕ → ℝ)
    (hf : ∀ i ≤ n, ∃ l : ℝ, Tendsto (fun m => f m i) atTop (𝓝 l))
    (hg : ∀ i ≤ n, ∃ l : ℝ, Tendsto (fun m => g m i) atTop (𝓝 l)) (k : ℕ) :
    ∃ l : ℝ, Tendsto (fun m => conv n (f m) (g m) k) atTop (𝓝 l) := by
  choose! lf hlf using hf
  choose! lg hlg using hg
  refine ⟨conv n lf lg k, ?_⟩
  unfold conv
  refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
  split_ifs
  · exact (hlf i (Nat.lt_succ_iff.1 (mem_range.1 hi))).mul (hlg j (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  · exact tendsto_const_nhds

/-- Finitely many convergent sequences have a common bound. -/
theorem exists_bound (n : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i ≤ n, ∃ l : ℝ, Tendsto (fun m => f m i) atTop (𝓝 l)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, ∀ i ≤ n, |f m i| ≤ B := by
  have h : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ (i ≤ n → ∀ m, |f m i| ≤ b) := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨l, hl⟩ := hf i hi
      obtain ⟨b, hb⟩ := hl.abs.bddAbove_range
      exact ⟨b, (abs_nonneg _).trans (hb ⟨0, rfl⟩), fun _ m => hb ⟨m, rfl⟩⟩
    · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  choose b hb0 hb using h
  exact ⟨∑ i ∈ range (n + 1), b i, sum_nonneg fun i _ => hb0 i, fun m i hi => (hb i hi m).trans
    (single_le_sum (f := b) (fun i _ => hb0 i) (mem_range.2 (by omega)))⟩

/-- **The expansion of the covariance** (05:23-27): `x⁻²(E[G] - E[F]E[F'])` from the expansions of order
`q + 2` whose first coefficients vanish. -/
theorem cov_expand (q : ℕ) (f f' g : ℕ → ℝ) {x B B' Cf Cf' Cg eF eF' eG : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hB : ∀ i ≤ q + 2, |f i| ≤ B) (hB' : ∀ i ≤ q + 2, |f' i| ≤ B')
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hF : |eF - ∑ i ∈ range (q + 2 + 1), f i * x ^ i| ≤ Cf * x ^ (q + 2 + 1))
    (hF' : |eF' - ∑ i ∈ range (q + 2 + 1), f' i * x ^ i| ≤ Cf' * x ^ (q + 2 + 1))
    (hG : |eG - ∑ i ∈ range (q + 2 + 1), g i * x ^ i| ≤ Cg * x ^ (q + 2 + 1)) :
    |(x⁻¹) ^ 2 * (eG - eF * eF') -
        ∑ i ∈ range (q + 1), (g (i + 2) - conv (q + 2) f f' (i + 2)) * x ^ i| ≤
      (Cg + Cf * (((q + 2 : ℕ) + 1) * B' + Cf') + ((q + 2 : ℕ) + 1) * B * Cf' +
        ((q + 2 : ℕ) + 1) * (((q + 2 : ℕ) + 1) * (B * B'))) * x ^ (q + 1) := by
  have hy : 0 < x ^ (q + 2 + 1) := by positivity
  have hy1 : x ^ (q + 2 + 1) ≤ 1 := pow_le_one₀ hx0.le hx1
  have hCf : 0 ≤ Cf := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hF) hy
  have hCf' : 0 ≤ Cf' := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hF') hy
  have hT := trunc_mul (q + 2) f f' hx0.le hx1 hB hB'
  have hS := abs_sum_pow_le (q + 2) f hx0.le hx1 hB
  have hS' := abs_sum_pow_le (q + 2) f' hx0.le hx1 hB'
  have hw : ∑ k ∈ range (q + 2 + 1), g k * x ^ k - ∑ k ∈ range (q + 2 + 1), conv (q + 2) f f' k * x ^ k =
      x ^ 2 * ∑ i ∈ range (q + 1), (g (i + 2) - conv (q + 2) f f' (i + 2)) * x ^ i := by
    rw [← sum_sub_distrib, sum_range_succ', sum_range_succ', hg0, conv_zero _ _ _ hf0]
    simp only [zero_add]
    rw [hg1, conv_one _ _ _ hf0 hf'0, mul_sum]
    simp only [zero_mul, sub_zero, add_zero]
    exact sum_congr rfl fun i _ => by rw [show i + 1 + 1 = i + 2 from rfl, pow_add]; ring
  set y := x ^ (q + 2 + 1) with hydef
  set S := ∑ i ∈ range (q + 2 + 1), f i * x ^ i
  set S' := ∑ i ∈ range (q + 2 + 1), f' i * x ^ i
  set Sg := ∑ i ∈ range (q + 2 + 1), g i * x ^ i
  set Sc := ∑ k ∈ range (q + 2 + 1), conv (q + 2) f f' k * x ^ k
  set V := ∑ i ∈ range (q + 1), (g (i + 2) - conv (q + 2) f f' (i + 2)) * x ^ i
  have hE' : |eF'| ≤ ((q + 2 : ℕ) + 1) * B' + Cf' := by
    have h1 : |eF'| ≤ |S'| + |eF' - S'| := by
      have := abs_add_le S' (eF' - S')
      rwa [add_sub_cancel] at this
    have h2 : Cf' * y ≤ Cf' := mul_le_of_le_one_right hCf' hy1
    linarith
  have t1 : |(eF - S) * eF'| ≤ Cf * y * (((q + 2 : ℕ) + 1) * B' + Cf') := by
    rw [abs_mul]
    exact mul_le_mul hF hE' (abs_nonneg _) (by positivity)
  have t2 : |S * (eF' - S')| ≤ ((q + 2 : ℕ) + 1) * B * (Cf' * y) := by
    rw [abs_mul]
    exact mul_le_mul hS hF' (abs_nonneg _) ((abs_nonneg _).trans hS)
  have key : |eG - eF * eF' - x ^ 2 * V| ≤ (Cg + Cf * (((q + 2 : ℕ) + 1) * B' + Cf') +
      ((q + 2 : ℕ) + 1) * B * Cf' + ((q + 2 : ℕ) + 1) * (((q + 2 : ℕ) + 1) * (B * B'))) * y := by
    rw [← hw, show eG - eF * eF' - (Sg - Sc) =
      (eG - Sg) - (eF - S) * eF' - S * (eF' - S') - (S * S' - Sc) by ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add hG t1)) t2)) hT).trans (le_of_eq ?_))
    ring
  have hx2 : (x⁻¹) ^ 2 * x ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx0.ne', one_pow]
  have e : (x⁻¹) ^ 2 * (eG - eF * eF') - V = (x⁻¹) ^ 2 * (eG - eF * eF' - x ^ 2 * V) := by
    rw [mul_sub _ _ (x ^ 2 * V), ← mul_assoc _ (x ^ 2), hx2, one_mul]
  have e2 : x ^ (q + 1) = (x⁻¹) ^ 2 * y := by
    rw [hydef, show q + 2 + 1 = 2 + (q + 1) by ring, pow_add x 2 (q + 1), ← mul_assoc, hx2, one_mul]
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x⁻¹) ^ 2), e2, mul_left_comm]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- The terms of an expansion above the order `p`. -/
theorem tail_bound (p q : ℕ) (hpq : p ≤ q) (v : ℕ → ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |∑ i ∈ range (q + 1), v i * x ^ i - ∑ i ∈ range (p + 1), v i * x ^ i| ≤
      (∑ i ∈ Ico (p + 1) (q + 1), |v i|) * x ^ (p + 1) := by
  rw [← sum_Ico_eq_sub _ (by omega : p + 1 ≤ q + 1), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1 (mem_Ico.1 hi).1) (abs_nonneg _)

/-- An expansion of `0` along arbitrarily small `x` has the coefficients `0`. -/
theorem coeff_zero_of_small (p : ℕ) (a : ℕ → ℝ) (C : ℝ)
    (h : ∀ r : ℝ, 0 < r → ∃ x : ℝ, 0 < x ∧ x ≤ r ∧ |∑ i ∈ range (p + 1), a i * x ^ i| ≤ C * x ^ (p + 1)) :
    ∀ i ≤ p, a i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    set T := ∑ j ∈ Ico (i + 1) (p + 1), |a j|
    have hT : 0 ≤ T := sum_nonneg fun _ _ => abs_nonneg _
    by_contra hne
    have hpos : 0 < |a i| := abs_pos.2 hne
    obtain ⟨x, hx0, hxr, hx⟩ := h (min 1 (|a i| / (2 * (T + |C| + 1)))) (by positivity)
    have hx1 : x ≤ 1 := hxr.trans (min_le_left _ _)
    have hx2 : x * (2 * (T + |C| + 1)) ≤ |a i| :=
      (le_div_iff₀ (by positivity)).1 (hxr.trans (min_le_right _ _))
    have hlow : ∑ j ∈ range (i + 1), a j * x ^ j = a i * x ^ i := by
      rw [sum_range_succ, sum_eq_zero fun j hj => ?_, zero_add]
      rw [ih j (mem_range.1 hj) ((mem_range.1 hj).le.trans hi), zero_mul]
    have ht := tail_bound i p hi a hx0.le hx1
    rw [hlow] at ht
    have h1 : C * x ^ (p + 1) ≤ |C| * x ^ (i + 1) :=
      mul_le_mul (le_abs_self C) (pow_le_pow_of_le_one hx0.le hx1 (by omega)) (by positivity) (abs_nonneg _)
    have h2 : |a i * x ^ i| ≤ (T + |C|) * x ^ (i + 1) := by
      have := abs_sub (∑ j ∈ range (p + 1), a j * x ^ j)
        (∑ j ∈ range (p + 1), a j * x ^ j - a i * x ^ i)
      rw [sub_sub_cancel] at this
      linarith
    rw [abs_mul, abs_of_pos (pow_pos hx0 i), pow_succ, mul_comm (x ^ i) x, ← mul_assoc] at h2
    have h3 := le_of_mul_le_mul_right h2 (pow_pos hx0 i)
    nlinarith [abs_nonneg C]

/-- Two expansions of one quantity, of orders `q` and `q'`, along arbitrarily small `x` have the same
coefficients up to the smaller order. -/
theorem coeff_unique_of_small (q q' : ℕ) (v v' : ℕ → ℝ) (C C' : ℝ)
    (h : ∀ r : ℝ, 0 < r → ∃ x z : ℝ, 0 < x ∧ x ≤ r ∧
      |z - ∑ i ∈ range (q + 1), v i * x ^ i| ≤ C * x ^ (q + 1) ∧
      |z - ∑ i ∈ range (q' + 1), v' i * x ^ i| ≤ C' * x ^ (q' + 1)) :
    ∀ i ≤ min q q', v i = v' i := by
  set p := min q q' with hp
  set T := ∑ i ∈ Ico (p + 1) (q + 1), |v i|
  set T' := ∑ i ∈ Ico (p + 1) (q' + 1), |v' i|
  have key := coeff_zero_of_small p (fun i => v i - v' i) (|C| + |C'| + T + T') fun r hr => by
    obtain ⟨x, z, hx0, hxr, h1, h2⟩ := h (min r 1) (lt_min hr one_pos)
    have hx1 : x ≤ 1 := hxr.trans (min_le_right _ _)
    refine ⟨x, hx0, hxr.trans (min_le_left _ _), ?_⟩
    have t1 := tail_bound p q (min_le_left _ _) v hx0.le hx1
    have t2 := tail_bound p q' (min_le_right _ _) v' hx0.le hx1
    have b1 : C * x ^ (q + 1) ≤ |C| * x ^ (p + 1) := mul_le_mul (le_abs_self C)
      (pow_le_pow_of_le_one hx0.le hx1 (by omega)) (by positivity) (abs_nonneg _)
    have b2 : C' * x ^ (q' + 1) ≤ |C'| * x ^ (p + 1) := mul_le_mul (le_abs_self C')
      (pow_le_pow_of_le_one hx0.le hx1 (by omega)) (by positivity) (abs_nonneg _)
    simp only [sub_mul, sum_sub_distrib]
    rw [abs_le] at h1 h2 t1 t2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, t1.1, t1.2, t2.1, t2.2]
  exact fun i hi => sub_eq_zero.1 (key i hi)

end YMFlow.M2.Proofs.CovExp
