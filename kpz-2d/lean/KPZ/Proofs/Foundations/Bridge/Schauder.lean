module

public import KPZ.Defs.Bridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Schauder functions and the bridge covariance
-/

namespace KPZ.Foundations.Bridge

open scoped Topology unitInterval

noncomputable section

private noncomputable def clamp (u : ℝ) : ℝ := min (max u 0) 1

/-- Blueprint: `def:bm-levelSchauder`. The tent `Λ(u) = max 0 (1 - |2u - 1|)`. -/
@[expose] public def tent (u : ℝ) : ℝ := max 0 (1 - |2 * u - 1|)

/-- The amplitude `2^{-n/2-1}` of the `n`th level Schauder functions. -/
@[expose] public def schauderAmp (n : ℕ) : ℝ := (1 / 2) * (Real.sqrt 2)⁻¹ ^ n

/-- Blueprint: `def:bm-levelSchauder`. The Schauder function `S_{n,k}(u) = 2^{-n/2-1} Λ(2^n u - k)`. -/
@[expose] public def levelSchauder (n k : ℕ) (u : ℝ) : ℝ := schauderAmp n * tent ((2 : ℝ) ^ n * u - k)

private lemma clamp_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clamp u = u := by
  unfold clamp
  rw [max_eq_left h0]
  exact min_eq_left h1

private lemma continuous_clamp : Continuous clamp := by
  unfold clamp; fun_prop

private lemma tent_of_nonpos {u : ℝ} (h : u ≤ 0) : tent u = 0 := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  apply max_eq_left; linarith

private lemma tent_of_one_le {u : ℝ} (h : 1 ≤ u) : tent u = 0 := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  apply max_eq_left; linarith

private lemma tent_of_mem_left {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : tent u = 2 * u := by
  unfold tent
  rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

private lemma tent_of_mem_right {u : ℝ} (h0 : 1 / 2 ≤ u) (h1 : u ≤ 1) : tent u = 2 - 2 * u := by
  unfold tent
  rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  ring

private lemma tent_half : tent (1 / 2) = 1 := by
  rw [tent_of_mem_left (by norm_num) le_rfl]; norm_num

private lemma continuous_tent : Continuous tent := by
  unfold tent; fun_prop

private lemma tent_nonneg (u : ℝ) : 0 ≤ tent u := le_max_left _ _

private lemma tent_le_one (u : ℝ) : tent u ≤ 1 := by
  unfold tent
  apply max_le zero_le_one
  have := abs_nonneg (2 * u - 1)
  linarith

private lemma tent_int (m : ℤ) : tent m = 0 := by
  rcases le_or_gt m 0 with h | h
  · exact tent_of_nonpos (by exact_mod_cast h)
  · exact tent_of_one_le (by exact_mod_cast h)

private lemma lt_of_tent_ne_zero {u : ℝ} (h : tent u ≠ 0) : 0 < u ∧ u < 1 := by
  constructor
  · by_contra hu
    exact h (tent_of_nonpos (not_lt.mp hu))
  · by_contra hu
    exact h (tent_of_one_le (not_lt.mp hu))

/-- The tent is affine on an interval `[i t, (i + 1) t]` of length `t = 1/(2c)`. -/
private lemma tent_midpoint_of_int (i : ℤ) (c : ℕ) (hc : 0 < c) :
    tent (i * ((2 * c : ℕ) : ℝ)⁻¹ + ((2 * c : ℕ) : ℝ)⁻¹ / 2) =
      (tent (i * ((2 * c : ℕ) : ℝ)⁻¹) + tent ((i + 1) * ((2 * c : ℕ) : ℝ)⁻¹)) / 2 := by
  have hq : (0 : ℝ) < ((2 * c : ℕ) : ℝ) := by positivity
  set t : ℝ := ((2 * c : ℕ) : ℝ)⁻¹ with ht
  have ht0 : 0 < t := inv_pos.mpr hq
  have hct : (c : ℝ) * t = 1 / 2 := by
    rw [ht]; push_cast; field_simp
  rcases lt_or_ge i 0 with h1 | h1
  · have : (i : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : i + 1 ≤ 0)
    have e1 : (i : ℝ) * t + t / 2 ≤ 0 := by nlinarith
    have e2 : (i : ℝ) * t ≤ 0 := by nlinarith
    have e3 : ((i : ℝ) + 1) * t ≤ 0 := by nlinarith
    rw [tent_of_nonpos e1, tent_of_nonpos e2, tent_of_nonpos e3]; norm_num
  rcases lt_or_ge i c with h2 | h2
  · have a1 : (0 : ℝ) ≤ i := by exact_mod_cast h1
    have a2 : (i : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : i + 1 ≤ (c : ℤ))
    have b0 : 0 ≤ (i : ℝ) * t := by positivity
    have b1 : ((i : ℝ) + 1) * t ≤ 1 / 2 := by nlinarith
    rw [tent_of_mem_left (by nlinarith) (by nlinarith), tent_of_mem_left b0 (by nlinarith),
      tent_of_mem_left (by nlinarith) b1]
    ring
  rcases lt_or_ge i (2 * c) with h3 | h3
  · have a1 : (c : ℝ) ≤ i := by exact_mod_cast h2
    have a2 : (i : ℝ) + 1 ≤ 2 * c := by exact_mod_cast (by omega : i + 1 ≤ 2 * (c : ℤ))
    have b0 : 1 / 2 ≤ (i : ℝ) * t := by nlinarith
    have b1 : ((i : ℝ) + 1) * t ≤ 1 := by nlinarith
    rw [tent_of_mem_right (by nlinarith) (by nlinarith), tent_of_mem_right b0 (by nlinarith),
      tent_of_mem_right (by nlinarith) b1]
    ring
  · have a1 : (2 * c : ℝ) ≤ i := by exact_mod_cast h3
    have b0 : 1 ≤ (i : ℝ) * t := by nlinarith
    rw [tent_of_one_le (by nlinarith), tent_of_one_le b0, tent_of_one_le (by nlinarith)]
    norm_num

/-! ### Schauder functions -/

public theorem schauderAmp_pos (n : ℕ) : 0 < schauderAmp n := by
  unfold schauderAmp; positivity

private lemma schauderAmp_sq (n : ℕ) : schauderAmp n ^ 2 = (4 * (2 : ℝ) ^ n)⁻¹ := by
  unfold schauderAmp
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : ((1 : ℝ) / 2) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
  rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, h2, h4, mul_inv]
  norm_num

public theorem schauder_nonneg (n k : ℕ) (u : ℝ) : 0 ≤ levelSchauder n k u :=
  mul_nonneg (schauderAmp_pos n).le (tent_nonneg _)

public theorem schauder_le_amp (n k : ℕ) (u : ℝ) : levelSchauder n k u ≤ schauderAmp n := by
  unfold levelSchauder
  calc schauderAmp n * tent _ ≤ schauderAmp n * 1 :=
        mul_le_mul_of_nonneg_left (tent_le_one _) (schauderAmp_pos n).le
    _ = _ := mul_one _

private lemma continuous_schauder (n k : ℕ) : Continuous (levelSchauder n k) := by
  unfold levelSchauder
  have := continuous_tent
  fun_prop

/-- At most one `k` has `S_{n,k}(u) ≠ 0`. -/
public theorem schauder_unique {n k k' : ℕ} {u : ℝ} (h : levelSchauder n k u ≠ 0) (h' : levelSchauder n k' u ≠ 0) :
    k = k' := by
  have h1 := lt_of_tent_ne_zero (fun e => h (by unfold levelSchauder; rw [e, mul_zero]))
  have h2 := lt_of_tent_ne_zero (fun e => h' (by unfold levelSchauder; rw [e, mul_zero]))
  have a : (k : ℝ) < k' + 1 := by linarith [h1.1, h2.2]
  have b : (k' : ℝ) < k + 1 := by linarith [h2.1, h1.2]
  have a' : k < k' + 1 := by exact_mod_cast a
  have b' : k' < k + 1 := by exact_mod_cast b
  omega

/-- Blueprint: `lem:bm-levelSchauder-props` (S2). -/
private lemma abs_sum_schauder_le (n : ℕ) (u : ℝ) (x : Fin (2 ^ n) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ k, |x k| ≤ M) : |∑ k : Fin (2 ^ n), x k * levelSchauder n k u| ≤ schauderAmp n * M := by
  by_cases h : ∃ k0 : Fin (2 ^ n), levelSchauder n k0 u ≠ 0
  · obtain ⟨k0, hk0⟩ := h
    rw [Finset.sum_eq_single k0]
    · rw [abs_mul, abs_of_nonneg (schauder_nonneg _ _ _), mul_comm (schauderAmp n)]
      exact mul_le_mul (hx k0) (schauder_le_amp _ _ _) (schauder_nonneg _ _ _) hM
    · intro k _ hk
      have : levelSchauder n k u = 0 := by
        by_contra hne
        exact hk (Fin.ext (schauder_unique hne hk0))
      rw [this, mul_zero]
    · simp
  · push Not at h
    simp only [h, mul_zero, Finset.sum_const_zero, abs_zero]
    exact mul_nonneg (schauderAmp_pos n).le hM

/-- Blueprint: `lem:bm-levelSchauder-cov`, Step 1: the level sum is bounded by `2^{-n-2}`. -/
private lemma abs_sum_schauder_mul_le (n : ℕ) (u v : ℝ) :
    |∑ k : Fin (2 ^ n), levelSchauder n k u * levelSchauder n k v| ≤ (4 * (2 : ℝ) ^ n)⁻¹ := by
  rw [← schauderAmp_sq, pow_two]
  have := abs_sum_schauder_le n u (fun k => levelSchauder n k v) (M := schauderAmp n)
    (schauderAmp_pos n).le (fun k => by
      rw [abs_of_nonneg (schauder_nonneg _ _ _)]; exact schauder_le_amp _ _ _)
  simpa only [mul_comm] using this

/-- Blueprint: `lem:bm-levelSchauder-props` (S4): `S_{n,k}` vanishes on the dyadic grid of level
`N ≤ n`. -/
private lemma schauder_dyadic (N e j k : ℕ) : levelSchauder (N + e) k ((j : ℝ) / 2 ^ N) = 0 := by
  unfold levelSchauder
  have : (2 : ℝ) ^ (N + e) * ((j : ℝ) / 2 ^ N) - k = (((j * 2 ^ e : ℕ) : ℤ) - k : ℤ) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [this, tent_int, mul_zero]

/-- Blueprint: `lem:bm-levelSchauder-props` (S5): for `n < N`, `S_{n,k}` is affine on each interval
`[j 2^{-N}, (j+1) 2^{-N}]`; here in midpoint form with `N = n + m + 1`. -/
private lemma schauder_midpoint (n m j k : ℕ) :
    levelSchauder n k ((2 * j + 1 : ℝ) / 2 ^ (n + m + 1 + 1)) =
      (levelSchauder n k ((j : ℝ) / 2 ^ (n + m + 1)) +
        levelSchauder n k (((j : ℝ) + 1) / 2 ^ (n + m + 1))) / 2 := by
  unfold levelSchauder
  set c : ℕ := 2 ^ m with hc
  have hc0 : 0 < c := by positivity
  have key := tent_midpoint_of_int ((j : ℤ) - k * (2 * c : ℕ)) c hc0
  have hcR : (c : ℝ) = 2 ^ m := by simp [hc]
  have e1 : (2 : ℝ) ^ n * ((j : ℝ) / 2 ^ (n + m + 1)) - k =
      (((j : ℤ) - k * (2 * c : ℕ) : ℤ) : ℝ) * ((2 * c : ℕ) : ℝ)⁻¹ := by
    push_cast; rw [hcR]; simp only [pow_succ, pow_add]; field_simp
  have e2 : (2 : ℝ) ^ n * ((j + 1 : ℝ) / 2 ^ (n + m + 1)) - k =
      ((((j : ℤ) - k * (2 * c : ℕ) : ℤ) : ℝ) + 1) * ((2 * c : ℕ) : ℝ)⁻¹ := by
    push_cast; rw [hcR]; simp only [pow_succ, pow_add]; field_simp
    try ring
  have e3 : (2 : ℝ) ^ n * ((2 * j + 1 : ℝ) / 2 ^ (n + m + 1 + 1)) - k =
      (((j : ℤ) - k * (2 * c : ℕ) : ℤ) : ℝ) * ((2 * c : ℕ) : ℝ)⁻¹ +
        ((2 * c : ℕ) : ℝ)⁻¹ / 2 := by
    push_cast; rw [hcR]; simp only [pow_succ, pow_add]; field_simp
    try ring
  rw [e1, e2, e3, key]
  ring

/-- Blueprint: `lem:bm-levelSchauder-props` (S6) and (S4): values of `S_{N,k}` on `D_{N+1}`. -/
private lemma schauder_level_mid (N j k : ℕ) :
    levelSchauder N k ((2 * j + 1 : ℝ) / 2 ^ (N + 1)) = if k = j then schauderAmp N else 0 := by
  unfold levelSchauder
  have e : (2 : ℝ) ^ N * ((2 * j + 1 : ℝ) / 2 ^ (N + 1)) - k = (j : ℝ) - k + 1 / 2 := by
    rw [pow_succ]; field_simp; ring
  rw [e]
  split_ifs with h
  · subst h
    have : (k : ℝ) - k + 1 / 2 = 1 / 2 := by ring
    rw [this, tent_half, mul_one]
  · rcases lt_or_gt_of_ne h with h' | h'
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h'
      rw [tent_of_one_le (by linarith), mul_zero]
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h'
      rw [tent_of_nonpos (by linarith), mul_zero]

/-- The level-`N` partial sum of `∑_h a_h(u) a_h(v)`, over `h ∈ {*} ∪ {(n,k) : n < N}`. -/
private noncomputable def kernelPartial (N : ℕ) (u v : ℝ) : ℝ :=
  clamp u * clamp v + ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), levelSchauder n k u * levelSchauder n k v

/-- Blueprint: `lem:bm-levelSchauder-cov`. The kernel `k(u,v) = ∑_{h ∈ ℋ} a_h(u) a_h(v)`, with the
sum over the Haar index set grouped by level. -/
private noncomputable def kernel (u v : ℝ) : ℝ :=
  clamp u * clamp v + ∑' n : ℕ, ∑ k : Fin (2 ^ n), levelSchauder n k u * levelSchauder n k v

private lemma kernelPartial_succ (N : ℕ) (u v : ℝ) :
    kernelPartial (N + 1) u v =
      kernelPartial N u v + ∑ k : Fin (2 ^ N), levelSchauder N k u * levelSchauder N k v := by
  unfold kernelPartial
  rw [Finset.sum_range_succ]
  ring

private lemma kernelPartial_symm (N : ℕ) (u v : ℝ) : kernelPartial N u v = kernelPartial N v u := by
  unfold kernelPartial
  simp only [mul_comm]

private lemma schauder_midpoint' {n N : ℕ} (hn : n < N) (j k : ℕ) :
    levelSchauder n k ((2 * j + 1 : ℝ) / 2 ^ (N + 1)) =
      (levelSchauder n k ((j : ℝ) / 2 ^ N) + levelSchauder n k (((j : ℝ) + 1) / 2 ^ N)) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  exact schauder_midpoint n m j k

private lemma kernelPartial_midpoint (N a : ℕ) (ha : a < 2 ^ N) (v : ℝ) :
    kernelPartial N ((2 * a + 1 : ℝ) / 2 ^ (N + 1)) v =
      (kernelPartial N ((a : ℝ) / 2 ^ N) v + kernelPartial N (((a : ℝ) + 1) / 2 ^ N) v) / 2 := by
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  have ha' : (a : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast ha
  have hl0 : 0 ≤ (a : ℝ) / 2 ^ N := by positivity
  have hl1 : (a : ℝ) / 2 ^ N ≤ 1 := by rw [div_le_one hp]; linarith
  have hr0 : 0 ≤ ((a : ℝ) + 1) / 2 ^ N := by positivity
  have hr1 : ((a : ℝ) + 1) / 2 ^ N ≤ 1 := by rw [div_le_one hp]; linarith
  have hmid : (2 * a + 1 : ℝ) / 2 ^ (N + 1) = ((a : ℝ) / 2 ^ N + ((a : ℝ) + 1) / 2 ^ N) / 2 := by
    rw [pow_succ]; field_simp; ring
  have hc : clamp ((2 * a + 1 : ℝ) / 2 ^ (N + 1)) =
      (clamp ((a : ℝ) / 2 ^ N) + clamp (((a : ℝ) + 1) / 2 ^ N)) / 2 := by
    have hm0 : 0 ≤ (2 * a + 1 : ℝ) / 2 ^ (N + 1) := by positivity
    have hm1 : (2 * a + 1 : ℝ) / 2 ^ (N + 1) ≤ 1 := by rw [hmid]; linarith
    rw [clamp_of_mem hm0 hm1, clamp_of_mem hl0 hl1, clamp_of_mem hr0 hr1, hmid]
  have hs : ∀ n ∈ Finset.range N,
      ∑ k : Fin (2 ^ n), levelSchauder n k ((2 * a + 1 : ℝ) / 2 ^ (N + 1)) * levelSchauder n k v =
        ((∑ k : Fin (2 ^ n), levelSchauder n k ((a : ℝ) / 2 ^ N) * levelSchauder n k v) +
          ∑ k : Fin (2 ^ n), levelSchauder n k (((a : ℝ) + 1) / 2 ^ N) * levelSchauder n k v) / 2 := by
    intro n hn
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [schauder_midpoint' (Finset.mem_range.mp hn)]
    ring
  unfold kernelPartial
  rw [hc, Finset.sum_congr rfl hs, ← Finset.sum_div, Finset.sum_add_distrib]
  ring

private lemma kernelPartial_midpoint_right (N b : ℕ) (hb : b < 2 ^ N) (u : ℝ) :
    kernelPartial N u ((2 * b + 1 : ℝ) / 2 ^ (N + 1)) =
      (kernelPartial N u ((b : ℝ) / 2 ^ N) + kernelPartial N u (((b : ℝ) + 1) / 2 ^ N)) / 2 := by
  rw [kernelPartial_symm, kernelPartial_midpoint N b hb, kernelPartial_symm N _ u,
    kernelPartial_symm N _ u]

/-! ### Arithmetic of minima -/

private lemma min_aux_old_new (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    (min ((b : ℝ) * t) (a * t) + min (((b : ℝ) + 1) * t) (a * t)) / 2 =
      min (((b : ℝ) + 1 / 2) * t) (a * t) := by
  rcases le_or_gt a b with h | h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith), min_eq_right (by nlinarith)]
    ring
  · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
    ring

private lemma min_aux_new_new (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    (min ((a : ℝ) * t) (b * t) + min ((a : ℝ) * t) (((b : ℝ) + 1) * t) +
        (min (((a : ℝ) + 1) * t) (b * t) + min (((a : ℝ) + 1) * t) (((b : ℝ) + 1) * t))) / 4
      + (if a = b then t / 4 else 0) =
      min (((a : ℝ) + 1 / 2) * t) (((b : ℝ) + 1 / 2) * t) := by
  rcases lt_trichotomy a b with h | h | h
  · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    have hne : ¬ a = b := h.ne
    simp only [hne, ↓reduceIte]
    rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith),
      min_eq_left (by nlinarith), min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
    ring
  · subst h
    simp only [↓reduceIte]
    rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith),
      min_eq_right (by nlinarith), min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
    ring
  · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    have hne : ¬ a = b := h.ne'
    simp only [hne, ↓reduceIte]
    rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith),
      min_eq_right (by nlinarith), min_eq_right (by nlinarith), min_eq_right (by nlinarith)]
    ring

private lemma sum_level_mid (N a b : ℕ) (ha : a < 2 ^ N) :
    ∑ k : Fin (2 ^ N), levelSchauder N k ((2 * a + 1 : ℝ) / 2 ^ (N + 1)) *
        levelSchauder N k ((2 * b + 1 : ℝ) / 2 ^ (N + 1)) =
      if a = b then (4 * (2 : ℝ) ^ N)⁻¹ else 0 := by
  simp only [schauder_level_mid]
  split_ifs with hab
  · subst hab
    rw [← schauderAmp_sq, pow_two, ← Finset.sum_range (fun k =>
      (if k = a then schauderAmp N else 0) * (if k = a then schauderAmp N else 0))]
    simp [Finset.sum_ite_eq', ha, mul_ite, ite_mul]
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : (k : ℕ) = a
    · have : (k : ℕ) ≠ b := fun h' => hab (h.symm.trans h')
      simp [this]
    · simp [h]

private lemma schauder_level_old (N a k : ℕ) : levelSchauder N k ((a : ℝ) / 2 ^ N) = 0 := by
  simpa using schauder_dyadic N 0 a k

private lemma new_eq (N b : ℕ) : (2 * b + 1 : ℝ) / 2 ^ (N + 1) = ((b : ℝ) + 1 / 2) * ((2 : ℝ) ^ N)⁻¹ := by
  rw [pow_succ]; field_simp

private lemma old_eq (N a : ℕ) : (a : ℝ) / 2 ^ N = (a : ℝ) * ((2 : ℝ) ^ N)⁻¹ := div_eq_mul_inv _ _

private lemma succ_eq (N b : ℕ) : ((b : ℝ) + 1) / 2 ^ N = ((b : ℝ) + 1) * ((2 : ℝ) ^ N)⁻¹ :=
  div_eq_mul_inv _ _

/-- The dyadic identity for the partial kernel of level `N`. -/
private theorem kernelPartial_dyadic (N : ℕ) (p q : ℕ) (hp : p ≤ 2 ^ N) (hq : q ≤ 2 ^ N) :
    kernelPartial N ((p : ℝ) / 2 ^ N) ((q : ℝ) / 2 ^ N) = min ((p : ℝ) / 2 ^ N) ((q : ℝ) / 2 ^ N) := by
  induction N generalizing p q with
  | zero =>
    have hp' : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    have hq' : (q : ℝ) ≤ 1 := by exact_mod_cast hq
    simp only [kernelPartial, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, div_one]
    rw [clamp_of_mem (Nat.cast_nonneg _) hp', clamp_of_mem (Nat.cast_nonneg _) hq']
    rcases le_total p q with h | h
    · have : (p : ℝ) ≤ q := by exact_mod_cast h
      rw [min_eq_left this]
      interval_cases p <;> interval_cases q <;> simp
    · have : (q : ℝ) ≤ p := by exact_mod_cast h
      rw [min_eq_right this]
      interval_cases p <;> interval_cases q <;> simp
  | succ N ih =>
    have ht0 : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹ := by positivity
    have hold : ∀ a : ℕ, ((2 * a : ℕ) : ℝ) / 2 ^ (N + 1) = (a : ℝ) / 2 ^ N := by
      intro a; rw [pow_succ]; push_cast; field_simp
    have hnew : ∀ a : ℕ, ((2 * a + 1 : ℕ) : ℝ) / 2 ^ (N + 1) = (2 * a + 1 : ℝ) / 2 ^ (N + 1) := by
      intro a; push_cast; rfl
    have oo : ∀ a b : ℕ, a ≤ 2 ^ N → b ≤ 2 ^ N →
        kernelPartial (N + 1) ((a : ℝ) / 2 ^ N) ((b : ℝ) / 2 ^ N) =
          min ((a : ℝ) / 2 ^ N) ((b : ℝ) / 2 ^ N) := by
      intro a b ha hb
      rw [kernelPartial_succ, ih a b ha hb]
      simp [schauder_level_old]
    have no : ∀ a b : ℕ, a < 2 ^ N → b ≤ 2 ^ N →
        kernelPartial (N + 1) ((2 * a + 1 : ℝ) / 2 ^ (N + 1)) ((b : ℝ) / 2 ^ N) =
          min ((2 * a + 1 : ℝ) / 2 ^ (N + 1)) ((b : ℝ) / 2 ^ N) := by
      intro a b ha hb
      have h1 := ih a b ha.le hb
      have h2 := ih (a + 1) b (by omega) hb
      push_cast at h2
      rw [kernelPartial_succ, kernelPartial_midpoint N a ha, h1, h2]
      have hz : ∑ k : Fin (2 ^ N), levelSchauder N k ((2 * a + 1 : ℝ) / 2 ^ (N + 1)) *
          levelSchauder N k ((b : ℝ) / 2 ^ N) = 0 := by simp [schauder_level_old]
      rw [hz, add_zero]
      simp only [old_eq, succ_eq, new_eq]
      exact min_aux_old_new b a ht0
    have nn : ∀ a b : ℕ, a < 2 ^ N → b < 2 ^ N →
        kernelPartial (N + 1) ((2 * a + 1 : ℝ) / 2 ^ (N + 1)) ((2 * b + 1 : ℝ) / 2 ^ (N + 1)) =
          min ((2 * a + 1 : ℝ) / 2 ^ (N + 1)) ((2 * b + 1 : ℝ) / 2 ^ (N + 1)) := by
      intro a b ha hb
      have i1 := ih a b ha.le hb.le
      have i2 := ih a (b + 1) ha.le (by omega)
      have i3 := ih (a + 1) b (by omega) hb.le
      have i4 := ih (a + 1) (b + 1) (by omega) (by omega)
      push_cast at i2 i3 i4
      rw [kernelPartial_succ, kernelPartial_midpoint N a ha,
        kernelPartial_midpoint_right N b hb, kernelPartial_midpoint_right N b hb,
        sum_level_mid N a b ha, i1, i2, i3, i4]
      have e4 : ((4 : ℝ) * 2 ^ N)⁻¹ = ((2 : ℝ) ^ N)⁻¹ / 4 := by field_simp
      rw [e4]
      simp only [old_eq, succ_eq, new_eq]
      have := min_aux_new_new a b ht0
      linarith
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' p <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' q
    · rw [hold, hold]
      exact oo a b (by rw [pow_succ] at hp; omega) (by rw [pow_succ] at hq; omega)
    · rw [hold, hnew, kernelPartial_symm, min_comm]
      exact no b a (by rw [pow_succ] at hq; omega) (by rw [pow_succ] at hp; omega)
    · rw [hnew, hold]
      exact no a b (by rw [pow_succ] at hp; omega) (by rw [pow_succ] at hq; omega)
    · rw [hnew, hnew]
      exact nn a b (by rw [pow_succ] at hp; omega) (by rw [pow_succ] at hq; omega)

/-! ### The infinite kernel -/

private lemma summable_level_bound : Summable (fun n : ℕ => ((4 : ℝ) * 2 ^ n)⁻¹) := by
  have : (fun n : ℕ => ((4 : ℝ) * 2 ^ n)⁻¹) = fun n => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
    funext n; rw [mul_inv, one_div, one_div, inv_pow]
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma summable_level (u v : ℝ) :
    Summable (fun n : ℕ => ∑ k : Fin (2 ^ n), levelSchauder n k u * levelSchauder n k v) :=
  Summable.of_norm_bounded summable_level_bound fun n => abs_sum_schauder_mul_le n u v

private lemma continuous_kernel : Continuous (fun x : ℝ × ℝ => kernel x.1 x.2) := by
  unfold kernel
  refine Continuous.add (by have := continuous_clamp; fun_prop) ?_
  refine continuous_tsum (u := fun n : ℕ => ((4 : ℝ) * 2 ^ n)⁻¹) (fun n => ?_)
    summable_level_bound (fun n x => abs_sum_schauder_mul_le n x.1 x.2)
  have := continuous_schauder
  fun_prop

private lemma tendsto_kernelPartial (u v : ℝ) :
    Filter.Tendsto (fun N => kernelPartial N u v) Filter.atTop (nhds (kernel u v)) := by
  unfold kernelPartial kernel
  exact ((summable_level u v).hasSum.tendsto_sum_nat).const_add _

private lemma dyadic_scale (N e p : ℕ) : ((p * 2 ^ e : ℕ) : ℝ) / 2 ^ (N + e) = (p : ℝ) / 2 ^ N := by
  push_cast; rw [pow_add]; field_simp

/-- The kernel is `min` on the dyadic grid. -/
private lemma kernel_dyadic (N p q : ℕ) (hp : p ≤ 2 ^ N) (hq : q ≤ 2 ^ N) :
    kernel ((p : ℝ) / 2 ^ N) ((q : ℝ) / 2 ^ N) = min ((p : ℝ) / 2 ^ N) ((q : ℝ) / 2 ^ N) := by
  refine tendsto_nhds_unique (tendsto_kernelPartial _ _) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hM
  have h1 := kernelPartial_dyadic (N + e) (p * 2 ^ e) (q * 2 ^ e)
    (by rw [pow_add]; exact Nat.mul_le_mul_right _ hp)
    (by rw [pow_add]; exact Nat.mul_le_mul_right _ hq)
  rw [dyadic_scale, dyadic_scale] at h1
  exact h1.symm

private lemma exists_dyadic_approx {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ p : ℕ → ℕ, (∀ N, p N ≤ 2 ^ N) ∧
      Filter.Tendsto (fun N => (p N : ℝ) / 2 ^ N) Filter.atTop (nhds u) := by
  refine ⟨fun N => ⌊(2 : ℝ) ^ N * u⌋₊, fun N => ?_, ?_⟩
  · have h : (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) ≤ 2 ^ N := by
      calc (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) ≤ 2 ^ N * u := Nat.floor_le (by positivity)
        _ ≤ 2 ^ N := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
    exact_mod_cast h
  · have hlow : ∀ N : ℕ, u - (1 / 2 : ℝ) ^ N ≤ (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) / 2 ^ N := by
      intro N
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * u)
      rw [le_div_iff₀ h2, sub_mul, one_div, inv_pow, inv_mul_cancel₀ h2.ne']
      linarith
    have hup : ∀ N : ℕ, (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) / 2 ^ N ≤ u := by
      intro N
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      rw [div_le_iff₀ h2]
      have := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ N * u by positivity)
      linarith
    have hg : Filter.Tendsto (fun N : ℕ => u - (1 / 2 : ℝ) ^ N) Filter.atTop (nhds u) := by
      simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds hlow hup

private lemma kernel_eq_min_unit {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    kernel u v = min u v := by
  obtain ⟨p, hp, hpt⟩ := exists_dyadic_approx hu0 hu1
  obtain ⟨q, hq, hqt⟩ := exists_dyadic_approx hv0 hv1
  have h1 : Filter.Tendsto (fun N => kernel ((p N : ℝ) / 2 ^ N) ((q N : ℝ) / 2 ^ N))
      Filter.atTop (nhds (kernel u v)) :=
    (continuous_kernel.tendsto (u, v)).comp (hpt.prodMk_nhds hqt)
  have h2 : Filter.Tendsto (fun N => min ((p N : ℝ) / 2 ^ N) ((q N : ℝ) / 2 ^ N))
      Filter.atTop (nhds (min u v)) := hpt.min hqt
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  exact (kernel_dyadic N _ _ (hp N) (hq N)).symm

private theorem bridgeSchauder_covariance (s t : unitInterval) :
    (∑' n : ℕ, ∑ k : Fin (2 ^ n), levelSchauder n k s * levelSchauder n k t) =
      min (s : ℝ) t - s * t := by
  have h := kernel_eq_min_unit s.2.1 s.2.2 t.2.1 t.2.2
  unfold kernel at h
  rw [clamp_of_mem s.2.1 s.2.2, clamp_of_mem t.2.1 t.2.2] at h
  linarith

private theorem log_levelIndex (n : ℕ) (k : Fin (2 ^ n)) :
    Nat.log 2 (2 ^ n + k.val) = n := by
  have hp : 0 < 2 ^ n := by positivity
  apply (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).2
  rw [pow_succ]
  have := k.isLt
  omega

/-- Enumerate the Schauder terms by their dyadic level and position. -/
@[expose] public def levelIndex : (Σ n : ℕ, Fin (2 ^ n)) ≃ ℕ :=
  Equiv.ofBijective (fun p => 2 ^ p.1 + p.2.val - 1) (by
    constructor
    · rintro ⟨n,k⟩ ⟨n',k'⟩ h
      have hp : 0 < 2 ^ n := by positivity
      have hp' : 0 < 2 ^ n' := by positivity
      change 2 ^ n + k.val - 1 = 2 ^ n' + k'.val - 1 at h
      have he : 2 ^ n + k.val = 2 ^ n' + k'.val := by omega
      have hl := congrArg (Nat.log 2) he
      rw [log_levelIndex, log_levelIndex] at hl
      subst n'
      have hk : k = k' := Fin.ext (by omega)
      subst k'
      rfl
    · intro m
      let n := Nat.log 2 (m + 1)
      have hlo : 2 ^ n ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
      have hhi : m + 1 < 2 ^ n * 2 := by
        rw [← pow_succ]
        exact Nat.lt_pow_succ_log_self (by decide) _
      refine ⟨⟨n, ⟨m + 1 - 2 ^ n, by omega⟩⟩, ?_⟩
      change 2 ^ n + (m + 1 - 2 ^ n) - 1 = m
      omega)

public theorem schauder_levelIndex (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) :
    KPZ.schauder (levelIndex ⟨n,k⟩ + 1) t = levelSchauder n k t := by
  have hp : 0 < 2 ^ n := by positivity
  have he : levelIndex ⟨n,k⟩ + 1 = 2 ^ n + k.val := by
    exact Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ n + k.val)
  have hlog := log_levelIndex n k
  rw [he, KPZ.schauder, hlog, Nat.add_sub_cancel_left]
  have hr : (2 : ℝ) ^ (-(n : ℝ) / 2) = (Real.sqrt 2)⁻¹ ^ n := by
    rw [show -(n : ℝ) / 2 = -(1 / 2 : ℝ) * n by ring,
      Real.rpow_mul_natCast (by norm_num), Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
  rw [hr]
  unfold levelSchauder schauderAmp tent
  set u : ℝ := 2 ^ n * t - k.val
  have hm (x : ℝ) : max 0 (x * 2) = max 0 x * 2 := by
    rw [max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), zero_mul]
  rcases le_total u (1 / 2) with h | h
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith),
      show 1 - (-(2 * u - 1)) = u * 2 by ring, hm]
    ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith),
      show 1 - (2 * u - 1) = (1 - u) * 2 by ring, hm]
    ring

public theorem hasSum_schauder_mul (s t : unitInterval) :
    HasSum (fun m : ℕ => KPZ.schauder (m + 1) s * KPZ.schauder (m + 1) t)
      (min (s : ℝ) t - s * t) := by
  apply levelIndex.hasSum_iff.mp
  simp only [Function.comp_def, schauder_levelIndex]
  let f (p : Σ n : ℕ, Fin (2 ^ n)) :=
    levelSchauder p.1 p.2 s * levelSchauder p.1 p.2 t
  change HasSum f _
  have hs : Summable f := (summable_sigma_of_nonneg (fun p =>
    mul_nonneg (schauder_nonneg _ _ _) (schauder_nonneg _ _ _))).2
      ⟨fun _ => summable_of_hasFiniteSupport (Set.toFinite _),
        by simpa only [tsum_fintype] using summable_level (s : ℝ) (t : ℝ)⟩
  rw [← bridgeSchauder_covariance s t]
  exact HasSum.sigma_of_hasSum (by simpa only [tsum_fintype] using
    (summable_level (s : ℝ) (t : ℝ)).hasSum) (fun _ => hasSum_fintype _) hs

end

end KPZ.Foundations.Bridge
