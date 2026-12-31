module

public import SigmaModel.Statements.Drift.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DriftReciprocalSums, DriftLogWeightedSums and DriftProduct

The grid equation gives the spacing and logarithmic increments of L2699–2707.
Their finite sums give L2684–2689 and the logarithmic weight used at L4260 and
L4661. Summation by parts and exponentiation give the relative product estimate
of L2690–2696 and L2708–2712.
-/

public section

open Finset Real

namespace SigmaModel

private lemma product_gamma_pos {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    0 < stiffGamma n L := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  exact div_pos (mul_pos (by linarith) (log_pos (by linarith))) (by positivity)

private lemma remaining_antitone {n L i j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β x y : ℝ} (hi : IsRemaining n β ((L : ℝ) ^ i) x)
    (hj : IsRemaining n β ((L : ℝ) ^ j) y) (hij : i ≤ j) : y ≤ x := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  apply ((logLength_strictMonoOn hn).le_iff_le hj.2.2.1 hi.2.2.1).mp
  rw [hi.2.2.2, hj.2.2.2, log_pow, log_pow]
  linarith only [mul_le_mul_of_nonneg_right hij' (log_nonneg (by linarith : 1 ≤ (L : ℝ)))]

private lemma log_difference_bounds {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    (x - y) / x ≤ log x - log y ∧ log x - log y ≤ (x - y) / y := by
  have hx := hy.trans_le hyx
  have hlo := one_sub_inv_le_log_of_pos (div_pos hx hy)
  have hhi := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne', inv_div, ← div_self hx.ne', ← sub_div] at hlo
  rw [log_div hx.ne' hy.ne', ← div_self hy.ne', ← sub_div] at hhi
  exact ⟨hlo, hhi⟩

private lemma remaining_step {n L i : ℕ} (hn : 3 ≤ n)
    {β x y : ℝ} (hi : IsRemaining n β ((L : ℝ) ^ i) x)
    (hj : IsRemaining n β ((L : ℝ) ^ (i + 1)) y) :
    x - y = stiffGamma n L + (log x - log y) / (2 * π) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hp : 0 < 2 * π := by positivity
  have hΦ : logLength n x - logLength n y = log L := by
    rw [hi.2.2.2, hj.2.2.2, log_pow, log_pow, Nat.cast_add, Nat.cast_one]
    ring
  unfold logLength at hΦ
  rw [← sub_div, div_eq_iff hd.ne'] at hΦ
  rw [stiffGamma, ← add_div, eq_div_iff hp.ne']
  linarith only [hΦ]

private lemma remaining_step_bounds {n L i : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β x y : ℝ} (hi : IsRemaining n β ((L : ℝ) ^ i) x)
    (hj : IsRemaining n β ((L : ℝ) ^ (i + 1)) y) (hy : 1 ≤ y) :
    stiffGamma n L ≤ x - y ∧ x - y ≤ 2 * stiffGamma n L := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hyx := remaining_antitone hn hL hi hj (Nat.le_succ i)
  have hlog₀ := sub_nonneg.mpr (log_le_log hy₀ hyx)
  have hlog := (log_difference_bounds hy₀ hyx).2.trans (div_le_self (sub_nonneg.mpr hyx) hy)
  have hp : 2 ≤ 2 * π := by linarith [pi_gt_three]
  have hstep := remaining_step hn hi hj
  refine ⟨?_, ?_⟩
  · linarith only [hstep, div_nonneg hlog₀ (show 0 ≤ 2 * π by positivity)]
  · have := (div_le_div_of_nonneg_right hlog (show 0 ≤ 2 * π by positivity)).trans
            (div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) (by norm_num) hp)
    linarith only [hstep, this]

private lemma sum_Ico_backward_difference {k j : ℕ} (hkj : k ≤ j) (f : ℕ → ℝ) :
    (∑ i ∈ Ico k j, (f i - f (i + 1))) = f k - f j := by
  simpa only [← sum_neg_distrib, neg_sub] using congrArg Neg.neg (sum_Ico_sub f hkj)

private lemma abs_inverse_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x⁻¹ - y⁻¹| = |x - y| / (x * y) := by
  rw [inv_sub_inv hx.ne' hy.ne', abs_div, abs_of_pos (mul_pos hx hy), abs_sub_comm y x]

private lemma reciprocal_variation_step {K x y b c : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hb : x / 2 ≤ b) (hc : y / 2 ≤ c) (hK : 0 ≤ K) (hinc : |c - b| ≤ K) :
    b⁻¹ ^ 2 + |c⁻¹ - b⁻¹| ≤ (4 + 4 * K) / (x * y) := by
  have hx := hy.trans_le hyx
  have hb₀ : 0 < b := (by positivity : 0 < x / 2).trans_le hb
  have hc₀ : 0 < c := (by positivity : 0 < y / 2).trans_le hc
  have hxy : 0 < x * y / 4 := by positivity
  have hbb : x * y / 4 ≤ b * b := by
    calc
      _ = (x / 2) * (y / 2) := by ring
      _ ≤ _ := mul_le_mul hb ((div_le_div_of_nonneg_right hyx (by norm_num)).trans hb)
        (by positivity) hb₀.le
  have hcb : x * y / 4 ≤ c * b := by
    calc
      _ = (y / 2) * (x / 2) := by ring
      _ ≤ _ := mul_le_mul hc hb (by positivity) hc₀.le
  rw [inv_pow, pow_two, ← one_div, abs_inverse_difference hc₀ hb₀]
  calc
    _ ≤ 1 / (x * y / 4) + K / (x * y / 4) := add_le_add
      (div_le_div_of_nonneg_left zero_le_one hxy hbb)
      ((div_le_div_of_nonneg_right hinc (mul_pos hc₀ hb₀).le).trans
        (div_le_div_of_nonneg_left hK hxy hcb))
    _ = _ := by rw [← add_div, div_div_eq_mul_div]; ring

private lemma reciprocal_log_step {γ K x y b : ℝ} (hγ : 0 < γ) (hy : 0 < y)
    (hb : x / 2 ≤ b) (hK : 0 ≤ K) (hclose : |b - x| ≤ K)
    (hlo : γ ≤ x - y) (hhi : x - y ≤ 2 * γ)
    (hstep : x - y = γ + (log x - log y) / (2 * π)) :
    |log x - log y - γ * b⁻¹| ≤ ((2 * γ) ^ 2 + 2 * γ + 2 * γ * K) / (x * y) := by
  have hyx : y ≤ x := by linarith
  have hx := hy.trans_le hyx
  have hb₀ : 0 < b := (by positivity : 0 < x / 2).trans_le hb
  have hxy := mul_pos hx hy
  obtain ⟨hlower, hupper⟩ := log_difference_bounds hy hyx
  have herr : |log x - log y - (x - y) / x| ≤ (2 * γ) ^ 2 / (x * y) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlower)]
    calc
      _ ≤ (x - y) / y - (x - y) / x := sub_le_sub_right hupper _
      _ = (x - y) ^ 2 / (x * y) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        ((sq_le_sq₀ (sub_nonneg.mpr hyx) (by positivity)).2 hhi) hxy.le
  have hd : |(x - y - γ) / x| ≤ 2 * γ / (x * y) := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlo) hx.le)]
    calc
      _ = ((log x - log y) / (2 * π)) / x := by rw [hstep, add_sub_cancel_left]
      _ ≤ ((2 * γ) / y) / x := by
        apply div_le_div_of_nonneg_right _ hx.le
        refine (div_le_self (sub_nonneg.mpr (log_le_log hy hyx)) ?_).trans
          (hupper.trans (div_le_div_of_nonneg_right hhi hy.le))
        linarith [pi_gt_three]
      _ = _ := by rw [div_div, mul_comm y x]
  have hinv : |x⁻¹ - b⁻¹| ≤ 2 * K / (x * y) := by
    rw [abs_inverse_difference hx hb₀, abs_sub_comm x b]
    have hxy' : x * y / 2 ≤ x * b := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hyx (by norm_num)).trans hb) hx.le
    calc
      _ ≤ K / (x * b) := div_le_div_of_nonneg_right hclose (mul_pos hx hb₀).le
      _ ≤ K / (x * y / 2) := div_le_div_of_nonneg_left hK (by positivity) hxy'
      _ = _ := by rw [div_div_eq_mul_div, mul_comm K]
  calc
    _ = |(log x - log y - (x - y) / x) + ((x - y - γ) / x + γ * (x⁻¹ - b⁻¹))| := by
      congr 1
      simp only [div_eq_mul_inv]
      ring
    _ ≤ |log x - log y - (x - y) / x| + (|(x - y - γ) / x| + γ * |x⁻¹ - b⁻¹|) := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
      rw [abs_mul, abs_of_pos hγ]
    _ ≤ _ := by
      convert add_le_add herr (add_le_add hd (mul_le_mul_of_nonneg_left hinv hγ.le)) using 1
      ring

private lemma remaining_reciprocal_budget {k j : ℕ} {γ : ℝ} (hkj : k ≤ j) (hγ : 0 < γ)
    (B : ℕ → ℝ) (hpos : ∀ i ∈ Icc k j, 0 < B i)
    (hgap : ∀ i ∈ Ico k j, γ ≤ B i - B (i + 1)) :
    (∑ i ∈ Ico k j, 1 / (B i * B (i + 1))) ≤ 1 / γ / B j := by
  have hpoint : ∀ i ∈ Ico k j, γ * (1 / (B i * B (i + 1))) ≤ (B (i + 1))⁻¹ - (B i)⁻¹ := by
    intro i hi
    have ⟨hki, hij⟩ := mem_Ico.mp hi
    have hp := hpos i (mem_Icc.mpr ⟨hki, hij.le⟩)
    have hq := hpos (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [inv_sub_inv hq.ne' hp.ne', mul_comm (B (i + 1)), mul_one_div]
    exact div_le_div_of_nonneg_right (hgap i hi) (mul_pos hp hq).le
  have hsum := sum_le_sum hpoint
  rw [← mul_sum, sum_Ico_sub (fun i => (B i)⁻¹) hkj] at hsum
  have hlast := hpos k (mem_Icc.mpr ⟨le_rfl, hkj⟩)
  calc
    _ ≤ (B j)⁻¹ / γ := (le_div_iff₀ hγ).2 (by
      rw [mul_comm]
      linarith only [hsum, inv_pos.mpr hlast])
    _ = _ := by simp only [div_eq_mul_inv]; ring

theorem DriftReciprocalSums.proof : DriftReciprocalSums.Stmt := by
  intro n L hn hL K hK
  let γ := stiffGamma n L
  let A := 4 + 4 * K
  let D := (2 * γ) ^ 2 + 2 * γ + 2 * γ * K
  have hγ : 0 < γ := product_gamma_pos hn hL
  have hA : 0 < A := by dsimp [A]; linarith
  have hD : 0 < D := by
    dsimp [D]
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))
      (by positivity)
  refine ⟨(A + D) / γ, 2 + 2 * K, by positivity, by linarith, ?_⟩
  intro β k j b B hkj hT hB hbinc
  have hlast := (hB j (mem_Icc.mpr ⟨hkj.le, le_rfl⟩)).1
  have hlarge : ∀ i ∈ Icc k j, 2 + 2 * K ≤ B i := fun i hi =>
    hT.trans (remaining_antitone hn hL (hB i hi).1 hlast (mem_Icc.mp hi).2)
  have hpos : ∀ i ∈ Icc k j, 0 < B i := fun i hi => by linarith [hlarge i hi]
  have hhalf : ∀ i ∈ Icc k j, B i / 2 ≤ b i := fun i hi => by
    linarith [hlarge i hi, (abs_le.mp (hB i hi).2.2).1]
  have hsteps : ∀ i ∈ Ico k j, γ ≤ B i - B (i + 1) ∧ B i - B (i + 1) ≤ 2 * γ := by
    intro i hi
    have ⟨hki, hij⟩ := mem_Ico.mp hi
    have hi' : i ∈ Icc k j := mem_Icc.mpr ⟨hki, hij.le⟩
    have hs : i + 1 ∈ Icc k j := mem_Icc.mpr ⟨by omega, by omega⟩
    exact remaining_step_bounds hn hL (hB i hi').1 (hB (i + 1) hs).1 (by linarith [hlarge _ hs])
  have hbudget := remaining_reciprocal_budget hkj.le hγ B hpos (fun i hi => (hsteps i hi).1)
  have hscale (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ A + D) :
      (∑ i ∈ Ico k j, a / (B i * B (i + 1))) ≤ (A + D) / γ / B j := by
    simp only [div_eq_mul_inv, ← mul_sum]
    have hbound := mul_le_mul_of_nonneg_left hbudget ha
    simp only [one_div] at hbound
    calc
      _ ≤ a * (γ⁻¹ / B j) := hbound
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right ha' (show 0 ≤ γ⁻¹ / B j by
          exact div_nonneg (inv_nonneg.mpr hγ.le) (by linarith)) using 1
        simp only [div_eq_mul_inv]
        ring
  constructor
  · refine (sum_le_sum ?_).trans (hscale A hA.le (le_add_of_nonneg_right hD.le))
    intro i hi
    have ⟨hki, hij⟩ := mem_Ico.mp hi
    have hi' : i ∈ Icc k j := mem_Icc.mpr ⟨hki, hij.le⟩
    have hs : i + 1 ∈ Icc k j := mem_Icc.mpr ⟨by omega, by omega⟩
    exact reciprocal_variation_step (hpos _ hs) (by linarith [(hsteps i hi).1])
      (hhalf i hi') (hhalf _ hs) hK (hbinc i hi)
  · rw [log_div (hpos k (mem_Icc.mpr ⟨le_rfl, hkj.le⟩)).ne'
        (hpos j (mem_Icc.mpr ⟨hkj.le, le_rfl⟩)).ne',
      ← sum_Ico_backward_difference hkj.le (fun i => log (B i)),
      mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum ?_).trans (hscale D hD.le (le_add_of_nonneg_left hA.le)))
    intro i hi
    have ⟨hki, hij⟩ := mem_Ico.mp hi
    have hi' : i ∈ Icc k j := mem_Icc.mpr ⟨hki, hij.le⟩
    have hs : i + 1 ∈ Icc k j := mem_Icc.mpr ⟨by omega, by omega⟩
    rw [abs_sub_comm]
    exact reciprocal_log_step hγ (hpos _ hs) (hhalf i hi') hK (hB i hi').2.2
      (hsteps i hi).1 (hsteps i hi).2 (remaining_step hn (hB i hi').1 (hB (i + 1) hs).1)

private lemma log_weight_step {γ x y b : ℝ} (hγ : 0 < γ) (hy : 1 ≤ y)
    (hgap : γ ≤ x - y) (hb : x / 2 ≤ b) :
    (1 + log x) ^ 2 / b ≤ (2 / γ) * ((1 + log x) ^ 3 - (1 + log y) ^ 3) := by
  have hy₀ := zero_lt_one.trans_le hy
  have hyx : y ≤ x := by linarith
  have hx := hy₀.trans_le hyx
  let a := 1 + log x
  let c := 1 + log y
  have hc : 0 ≤ c := by dsimp [c]; linarith [log_nonneg hy]
  have hca : c ≤ a := by dsimp [a, c]; linarith [log_le_log hy₀ hyx]
  have hlog : γ / x ≤ a - c := by
    have := (div_le_div_of_nonneg_right hgap hx.le).trans (log_difference_bounds hy₀ hyx).1
    simpa only [a, c, add_sub_add_left_eq_sub] using this
  have hinv : 1 / b ≤ (2 / γ) * (a - c) := calc
    _ ≤ 1 / (x / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hb
    _ = (2 / γ) * (γ / x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hcube : a ^ 2 * (a - c) ≤ a ^ 3 - c ^ 3 := by
    have heq : a ^ 3 - c ^ 3 - a ^ 2 * (a - c) = c * (a + c) * (a - c) := by ring
    rw [← sub_nonneg, heq]
    exact mul_nonneg (mul_nonneg hc (add_nonneg (hc.trans hca) hc)) (sub_nonneg.mpr hca)
  calc
    _ = a ^ 2 * (1 / b) := by dsimp [a]; ring
    _ ≤ a ^ 2 * ((2 / γ) * (a - c)) := mul_le_mul_of_nonneg_left hinv (sq_nonneg a)
    _ = (2 / γ) * (a ^ 2 * (a - c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcube (by positivity)

theorem DriftLogWeightedSums.proof : DriftLogWeightedSums.Stmt := by
  intro n L hn hL K hK
  have hγ := product_gamma_pos hn hL
  refine ⟨2 / stiffGamma n L, 2 + 2 * K, by positivity, by linarith, ?_⟩
  intro β k j b B hkj hT hB _
  have hlast := (hB j (mem_Icc.mpr ⟨hkj.le, le_rfl⟩)).1
  have hlarge : ∀ i ∈ Icc k j, 2 + 2 * K ≤ B i := fun i hi =>
    hT.trans (remaining_antitone hn hL (hB i hi).1 hlast (mem_Icc.mp hi).2)
  have hpoint : ∀ i ∈ Ico k j, (1 + log (B i)) ^ 2 / b i ≤
      (2 / stiffGamma n L) * ((1 + log (B i)) ^ 3 - (1 + log (B (i + 1))) ^ 3) := by
    intro i hi
    have ⟨hki, hij⟩ := mem_Ico.mp hi
    have hi' : i ∈ Icc k j := mem_Icc.mpr ⟨hki, hij.le⟩
    have hs : i + 1 ∈ Icc k j := mem_Icc.mpr ⟨by omega, by omega⟩
    have hy : 1 ≤ B (i + 1) := by linarith [hlarge _ hs]
    have hgap := (remaining_step_bounds hn hL (hB i hi').1 (hB _ hs).1 hy).1
    exact log_weight_step hγ hy hgap (by
      linarith [hlarge i hi', (abs_le.mp (hB i hi').2.2).1])
  refine (sum_le_sum hpoint).trans ?_
  rw [← mul_sum, sum_Ico_backward_difference hkj.le (fun i => (1 + log (B i)) ^ 3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_self _ (pow_nonneg (by linarith [log_nonneg (by linarith : 1 ≤ B j)]) _)

private lemma partial_sum_term {k j : ℕ} {u : ℕ → ℝ} {U : ℝ}
    (hU : ∀ m ∈ Icc k j, |∑ i ∈ Ico k m, u i| ≤ U)
    {i : ℕ} (hi : i ∈ Ico k j) : |u i| ≤ 2 * U := by
  have ⟨hki, hij⟩ := mem_Ico.mp hi
  have hp := hU i (mem_Icc.mpr ⟨hki, hij.le⟩)
  have hq := hU (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have heq : u i = (∑ r ∈ Ico k (i + 1), u r) - ∑ r ∈ Ico k i, u r := by
    rw [sum_Ico_succ_top hki]
    ring
  calc
    _ ≤ |∑ r ∈ Ico k (i + 1), u r| + |∑ r ∈ Ico k i, u r| :=
      by rw [heq]; exact abs_sub _ _
    _ ≤ _ := by linarith

private lemma weighted_partial_sum {k j : ℕ} {u w : ℕ → ℝ} {U : ℝ} (hkj : k ≤ j)
    (hU : ∀ m ∈ Icc k j, |∑ i ∈ Ico k m, u i| ≤ U) :
    |∑ i ∈ Ico k j, u i * w i| ≤ U * (|w j| + ∑ i ∈ Ico k j, |w (i + 1) - w i|) := by
  let P := fun m => ∑ i ∈ Ico k m, u i
  have hP (i : ℕ) (hi : i ∈ Ico k j) : P (i + 1) = P i + u i :=
    sum_Ico_succ_top (mem_Ico.mp hi).1 u
  have hPk : P k = 0 := by simp [P]
  have hPj : |P j| ≤ U := hU j (mem_Icc.mpr ⟨hkj, le_rfl⟩)
  have hidentity : (∑ i ∈ Ico k j, u i * w i) =
      P j * w j - ∑ i ∈ Ico k j, P (i + 1) * (w (i + 1) - w i) := by
    calc
      _ = (∑ i ∈ Ico k j, (P (i + 1) * w (i + 1) - P i * w i)) -
          ∑ i ∈ Ico k j, P (i + 1) * (w (i + 1) - w i) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i hi => by rw [hP i hi]; ring
      _ = _ := by rw [sum_Ico_sub (fun i => P i * w i) hkj, hPk, zero_mul, sub_zero]
  rw [hidentity]
  calc
    _ ≤ |P j * w j| + |∑ i ∈ Ico k j, P (i + 1) * (w (i + 1) - w i)| := abs_sub _ _
    _ ≤ U * |w j| + ∑ i ∈ Ico k j, U * |w (i + 1) - w i| := by
      refine add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_))
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hPj (abs_nonneg _)
      · intro i hi
        have ⟨hki, hij⟩ := mem_Ico.mp hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hU _ (mem_Icc.mpr ⟨by omega, by omega⟩)) (abs_nonneg _)
    _ = _ := by rw [← mul_sum, mul_add]

private lemma log_one_add_error {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have hsmall : |(-t)| < 1 := by rw [abs_neg]; linarith
  have h := abs_log_sub_add_sum_range_le hsmall 1
  have h' : |log (1 + t) - t| ≤ |t| ^ 2 / (1 - |t|) := by
    simpa only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, abs_neg,
      sub_neg_eq_add, sub_eq_add_neg, neg_neg, Nat.reduceAdd, add_comm] using h
  refine h'.trans ?_
  rw [← sq_abs t, div_le_iff₀ (by linarith : 0 < 1 - |t|)]
  nlinarith only [mul_nonneg (sq_nonneg |t|) (show 0 ≤ 1 - 2 * |t| by linarith)]

private lemma product_log_step {a ε b M E : ℝ}
    (hb : 1 ≤ b) (hM : |a| + E ≤ M) (hE : 0 ≤ E) (hbig : 2 * M ≤ b)
    (hε : |ε| ≤ E / b ^ 2) :
    0 < 1 - a / b + ε ∧ |log (1 - a / b + ε) + a / b| ≤ (2 * M ^ 2 + E) * b⁻¹ ^ 2 := by
  have hb₀ := zero_lt_one.trans_le hb
  have hε' : |ε| ≤ E / b := by
    refine hε.trans (div_le_div_of_nonneg_left hE hb₀ ?_)
    nlinarith [mul_nonneg hb₀.le (sub_nonneg.mpr hb)]
  let t := -(a / b) + ε
  have hsize : |t| ≤ M / b := by
    calc
      _ ≤ |-(a / b)| + |ε| := abs_add_le _ _
      _ ≤ |a| / b + E / b := by rw [abs_neg, abs_div, abs_of_pos hb₀]; gcongr
      _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right hM hb₀.le
  have ht : |t| ≤ 1 / 2 := hsize.trans ((div_le_iff₀ hb₀).2 (by linarith))
  have hf : 1 - a / b + ε = 1 + t := by dsimp [t]; ring
  refine ⟨by rw [hf]; linarith [(abs_le.mp ht).1], ?_⟩
  have ht₂ : t ^ 2 ≤ (M / b) ^ 2 := by
    rw [← sq_abs t]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hsize)).2 hsize
  have herr : log (1 - a / b + ε) + a / b = (log (1 + t) - t) + ε := by
    rw [hf]
    dsimp [t]
    ring
  rw [herr]
  calc
    _ ≤ |log (1 + t) - t| + |ε| := abs_add_le _ _
    _ ≤ 2 * (M / b) ^ 2 + E / b ^ 2 := add_le_add
      ((log_one_add_error ht).trans (mul_le_mul_of_nonneg_left ht₂ (by norm_num))) hε
    _ = _ := by simp only [div_eq_mul_inv, mul_pow, inv_pow]; ring

private lemma product_log_reference {n L : ℕ} (hn : 3 ≤ n)
    {x y lambda S r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hS : |stiffGamma n L * S - log (x / y)| ≤ r) :
    |(lambda * log L) * S + log (y / x) * (lambda / (((n : ℝ) - 2) / (2 * π)))| ≤
      |lambda / (((n : ℝ) - 2) / (2 * π))| * r := by
  let s := lambda / (((n : ℝ) - 2) / (2 * π))
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n : ℝ) - 2 ≠ 0 := by linarith
  have hcoef : lambda * log L = s * stiffGamma n L := by
    dsimp [s, stiffGamma]
    field_simp [hd, pi_ne_zero]
  have hlog : log (y / x) = -log (x / y) := by
    rw [log_div hy.ne' hx.ne', log_div hx.ne' hy.ne']
    ring
  rw [hcoef, hlog, show s * stiffGamma n L * S + -log (x / y) * s =
    s * (stiffGamma n L * S - log (x / y)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left hS (abs_nonneg s)

private lemma relative_product_of_log_bound {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) {z r : ℝ} (hr : r ≤ 1)
    (hlog : |(∑ i ∈ s, log (f i)) - z| ≤ r) :
    ∃ δ : ℝ, |δ| ≤ 2 * r ∧ (∏ i ∈ s, f i) = exp z * (1 + δ) := by
  let e := (∑ i ∈ s, log (f i)) - z
  refine ⟨exp e - 1, (abs_exp_sub_one_le (hlog.trans hr)).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left hlog (by norm_num)
  · rw [show 1 + (exp e - 1) = exp e by ring, ← exp_add,
      show z + e = ∑ i ∈ s, log (f i) by dsimp [e]; ring,
      ← log_prod (fun i hi => (hf i hi).ne'), exp_log (prod_pos hf)]

theorem DriftProduct.proof : DriftProduct.Stmt := by
  intro n L hn hL K lambda U E hK hU hE
  obtain ⟨R, T, hR, hT, hrecip⟩ := DriftReciprocalSums.proof n L hn hL K hK
  let a := lambda * log L
  let s := lambda / (((n : ℝ) - 2) / (2 * π))
  let M := 1 + |a| + 2 * U + E
  let D := (2 * M ^ 2 + E) * R + U * (2 + R) + |s| * R
  have hM : 0 < M := by dsimp [M]; linarith [abs_nonneg a]
  have hD : 0 < D := by
    dsimp [D]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (by positivity) hR) (by positivity)) (by positivity)
  refine ⟨2 * D, max T (max (2 + 2 * K + 4 * M) D), by positivity,
    hT.trans_le (le_max_left _ _), ?_⟩
  intro β k j b B u ε hkj hthreshold hB hbinc hpartial hε
  have hTj := (le_max_left T (max (2 + 2 * K + 4 * M) D)).trans hthreshold
  have hmax := (le_max_right T _).trans hthreshold
  have hDj := (le_max_right (2 + 2 * K + 4 * M) D).trans hmax
  have hlarge : ∀ i ∈ Icc k j, 2 + 2 * K + 4 * M ≤ B i := by
    intro i hi
    exact ((le_max_left _ D).trans hmax).trans
      (remaining_antitone hn hL (hB i hi).1 (hB j (mem_Icc.mpr ⟨hkj.le, le_rfl⟩)).1
        (mem_Icc.mp hi).2)
  have hBj : 0 < B j := hT.trans_le hTj
  have hBk : 0 < B k := by linarith [hlarge k (mem_Icc.mpr ⟨le_rfl, hkj.le⟩)]
  have hjmem : j ∈ Icc k j := mem_Icc.mpr ⟨hkj.le, le_rfl⟩
  have hhalf : ∀ i ∈ Icc k j, B i / 2 ≤ b i := by
    intro i hi
    linarith [hlarge i hi, (abs_le.mp (hB i hi).2.2).1]
  obtain ⟨hbudget, hlog⟩ := hrecip β k j b B hkj hTj hB hbinc
  have hsq : (∑ i ∈ Ico k j, (b i)⁻¹ ^ 2) ≤ R / B j := by
    exact (sum_le_sum (fun _ _ => le_add_of_nonneg_right (abs_nonneg _))).trans hbudget
  have hvar : (∑ i ∈ Ico k j, |(b (i + 1))⁻¹ - (b i)⁻¹|) ≤ R / B j := by
    exact (sum_le_sum (fun _ _ => le_add_of_nonneg_left (sq_nonneg _))).trans hbudget
  have hlast : |(b j)⁻¹| ≤ 2 / B j := by
    rw [abs_of_pos (inv_pos.mpr (hB j hjmem).2.1), ← one_div]
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (hhalf j hjmem)).trans_eq
      (by rw [div_div_eq_mul_div, one_mul])
  have hu : |∑ i ∈ Ico k j, u i * (b i)⁻¹| ≤ U * (2 + R) / B j := by
    refine (weighted_partial_sum hkj.le hpartial).trans ?_
    rw [mul_div_assoc, add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add hlast hvar) hU
  let f := fun i => 1 - (a + u i) / b i + ε i
  have hpoint : ∀ i ∈ Ico k j, 0 < f i ∧
      |log (f i) + (a + u i) / b i| ≤ (2 * M ^ 2 + E) * (b i)⁻¹ ^ 2 := by
    intro i hi
    have hi' : i ∈ Icc k j := mem_Icc.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.le⟩
    have ha : |a + u i| + E ≤ M := by
      have := (abs_add_le a (u i)).trans (add_le_add le_rfl (partial_sum_term hpartial hi))
      dsimp [M]
      linarith
    exact product_log_step (by linarith [hhalf i hi', hlarge i hi']) ha hE
      (by linarith [hhalf i hi', hlarge i hi']) (hε i hi)
  have htotal :
      |(∑ i ∈ Ico k j, log (f i)) + a * (∑ i ∈ Ico k j, (b i)⁻¹) +
        (∑ i ∈ Ico k j, u i * (b i)⁻¹)| ≤ (2 * M ^ 2 + E) * R / B j := by
    calc
      _ = |∑ i ∈ Ico k j, (log (f i) + (a + u i) / b i)| := by
        simp only [div_eq_mul_inv, add_mul, sum_add_distrib, ← mul_sum, add_assoc]
      _ ≤ ∑ i ∈ Ico k j, |log (f i) + (a + u i) / b i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico k j, (2 * M ^ 2 + E) * (b i)⁻¹ ^ 2 := sum_le_sum fun i hi => (hpoint i hi).2
      _ = (2 * M ^ 2 + E) * ∑ i ∈ Ico k j, (b i)⁻¹ ^ 2 := by rw [mul_sum]
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have href : |a * (∑ i ∈ Ico k j, (b i)⁻¹) + log (B j / B k) * s| ≤ |s| * R / B j := by
    rw [mul_div_assoc]
    exact product_log_reference hn hBk hBj hlog
  have herror : |(∑ i ∈ Ico k j, log (f i)) - log (B j / B k) * s| ≤ D / B j := by
    let F := ∑ i ∈ Ico k j, log (f i)
    let W := ∑ i ∈ Ico k j, (b i)⁻¹
    let V := ∑ i ∈ Ico k j, u i * (b i)⁻¹
    change |F - log (B j / B k) * s| ≤ _
    calc
      _ = |(F + a * W + V) - V - (a * W + log (B j / B k) * s)| := by congr 1; ring
      _ ≤ (|F + a * W + V| + |V|) + |a * W + log (B j / B k) * s| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := by
        dsimp [D]
        rw [add_div, add_div]
        exact add_le_add (add_le_add htotal hu) href
  obtain ⟨δ, hδ, hprod⟩ := relative_product_of_log_bound (fun i hi => (hpoint i hi).1)
    ((div_le_iff₀ hBj).2 (by linarith)) herror
  refine ⟨δ, hδ.trans_eq (by rw [mul_div_assoc]), ?_⟩
  rw [rpow_def_of_pos (div_pos hBj hBk)]
  exact hprod

end SigmaModel
