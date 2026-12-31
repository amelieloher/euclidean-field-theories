module

public import Phi44Eps.Proofs.S9.Covariance.LowOrder
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.TaylorSeries.Main
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The covariance at a source of moderate amplitude

Paper `paper/phi44eps.tex`, lines 2938–2949 (proof of Proposition 9.6, Step 3). The number `s = g_R^{-1/32}` is given by `s ≥ 1` and `s^{32} g_R = 1`. The source `k` has an amplitude of at most `s⁴` and vanishes outside the ball of
radius `s R` around `x`, and `|x-y| ≤ s R`. The terms of order `3 ≤ n < 64 + j` are bounded by `WeakData.pair_term_le`, the others by `Decaying.pair_tail_le`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceCov

open Derivatives

/-- `(2n)!/(2n-2)! ≤ (2n)²`. -/
private theorem factorial_le {n : ℕ} (hn : 1 ≤ n) : ((2 * n - 2).factorial : ℝ)⁻¹ * (2 * n).factorial ≤ (2 * n : ℝ) ^ 2 := by
  have hm : (0 : ℝ) < (2 * n - 2).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [inv_mul_le_iff₀ hm, ← Nat.factorial_mul_descFactorial (show 2 ≤ 2 * n by omega)]
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.descFactorial_le_pow _ _) hm.le

/-- **The covariance at a source of moderate amplitude** (lines 2938–2949). -/
theorem exists_near_series {c : ℝ} (hc : 0 < c) (C : ℝ) (Cnk : ℕ → ℕ → ℝ) (j : ℕ) :
    ∃ s₀ B : ℝ, 2 ≤ s₀ ∧ 0 ≤ B ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, WeakData c C Cnk ε g lam R → ∀ s : ℝ, s₀ ≤ s → s ^ 32 * runningCoupling ε g lam R = 1 →
      ∀ a : ℝ, 0 ≤ a → a ≤ s ^ 4 → ∀ (x : Site) (k : Field), k.support.Finite → (∀ z, |k z| ≤ a * probeSize ε R * wt R x z) → (∀ z, s * R < ‖siteToSpace z - siteToSpace x‖ → k z = 0) →
        ∀ F : Finset Site, (∀ y ∈ F, ‖siteToSpace y - siteToSpace x‖ ≤ s * R) →
          ∑ y ∈ F, wt R x y ^ j * |pairMoment (cutLaw ε g lam R 0) x y - fieldCov (cutLaw ε g lam R k) x y - covarianceFirstTerm ε g lam R k x y| ≤
            B * (runningCoupling ε g lam R ^ 2 * (1 + a) ^ 16 * R ^ alphaExp ε) := by
  let n₀ := 64 + j
  let β₁ : ℕ → ℝ := fun n => if n < n₀ then |Cnk n (j + (2 * n - 2))| else 0
  let β₂ : ℕ → ℝ := fun n => 2 ^ j * (2 * n : ℝ) ^ 2 * (1 / 4) ^ n
  have hβ₁ (n : ℕ) : 0 ≤ β₁ n := by
    simp only [β₁]
    split_ifs <;> positivity
  have hβ₂ (n : ℕ) : 0 ≤ β₂ n := by positivity
  have hsum : Summable fun n => β₁ n + β₂ n := by
    refine (summable_of_ne_finset_zero (s := range n₀) fun n hn => ite_eq_right (by simpa using hn)).add ?_
    refine ((summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 4 : ℝ)) (by norm_num)).mul_left (2 ^ j * 4)).congr fun n => ?_
    simp only [β₂]
    ring
  set C' := 27 * C * 4 ^ 4 * 8 with hC'
  refine ⟨max 2 |C'|, ∑' n, (β₁ (n + 3) + β₂ (n + 3)), le_max_left _ _, tsum_nonneg fun n => add_nonneg (hβ₁ _) (hβ₂ _),
    fun {ε g lam R} H s hs hsg a ha has x k hkf hk hk0 F hF => ?_⟩
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  have hν2 := probeSize_sq (ε := ε) hR
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hG := H.coupling_pos
  have hsR : 0 < s * R := by positivity
  have hP : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  -- the majorant of the source and of the two indicators
  set f := ballSource ε R (siteToSpace x) (2 * s) (4 * s ^ 5) with hf
  have hf0 : ∀ z, 0 ≤ f z := ballSource_nonneg hR _ _ (by positivity)
  have hff : f.support.Finite := ballSource_finite hR _ (by linarith) _
  have hk5 (z : Site) : |k z| ≤ 2 * s ^ 5 * probeSize ε R := by
    by_cases hz : s * R < ‖siteToSpace z - siteToSpace x‖
    · rw [hk0 z hz, abs_zero]
      positivity
    · have h2 : ‖siteToSpace z - siteToSpace x‖ / R ≤ s := (div_le_iff₀ hR).2 (not_lt.1 hz)
      have hw := (wt_pos hR x z).le
      calc _ ≤ a * probeSize ε R * wt R x z := hk z
        _ ≤ s ^ 4 * probeSize ε R * (2 * s) := mul_le_mul (mul_le_mul_of_nonneg_right has hν.le) (by rw [wt_eq]; linarith) hw (by positivity)
        _ = _ := by ring
  have hs5 : 1 ≤ s ^ 5 := one_le_pow₀ (by linarith)
  have hmaj (y : Site) (hy : y ∈ F) (z : Site) : |k z| + 2 * (if z = x ∨ z = y then probeSize ε R else 0) ≤ f z := by
    by_cases hz : ‖siteToSpace z - siteToSpace x‖ ≤ 2 * s * R
    · rw [hf, ballSource_eq hz]
      have h1 : (if z = x ∨ z = y then probeSize ε R else 0) ≤ s ^ 5 * probeSize ε R := by
        split_ifs
        · exact le_mul_of_one_le_left hν.le hs5
        · positivity
      linarith [hk5 z]
    · have h1 : ¬(z = x ∨ z = y) := by
        rintro (rfl | rfl)
        · exact hz (by rw [sub_self, norm_zero]; positivity)
        · exact hz (by linarith [hF _ hy])
      rw [ite_eq_right h1, hk0 z (by linarith [not_le.1 hz]), abs_zero, mul_zero, add_zero]
      exact hf0 z
  -- its fourth cumulant
  set X := -logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 4 => f) with hXdef
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ inv_pos.2 hs0
  have hsu : s * u = 1 := hu ▸ mul_inv_cancel₀ hs0.ne'
  have hu2 : u ≤ 1 / 2 := by rw [hu, one_div]; exact inv_anti₀ two_pos hs2
  have hX8 : X ≤ u ^ 8 := by
    have h1 : X ≤ 27 * C * (4 * s ^ 5) ^ 4 * (2 * s) ^ 3 * runningCoupling ε g lam R :=
      (neg_le_abs _).trans (H.fourth_le hc.le (siteToSpace x) (by linarith) (by positivity))
    have h2 : C' ≤ s := (le_abs_self _).trans ((le_max_right _ _).trans hs)
    calc X ≤ 27 * C * (4 * s ^ 5) ^ 4 * (2 * s) ^ 3 * runningCoupling ε g lam R := h1
      _ = C' * (s ^ 23 * runningCoupling ε g lam R) * (s * u) ^ 9 := by rw [hsu, hC']; ring
      _ = C' * u ^ 9 * (s ^ 32 * runningCoupling ε g lam R) := by ring
      _ ≤ s * u ^ 9 := by rw [hsg, mul_one]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = u ^ 8 * (s * u) := by ring
      _ = _ := by rw [hsu, mul_one]
  have hX12 : X < 12 := by
    have : u ^ 8 ≤ 1 := pow_le_one₀ hu0.le (by linarith)
    linarith
  have hX0 : 0 ≤ X := (taylorSeriesAtZero ε H.eps5 g lam R H.param hR H.chi f hf0 hff hX12).1
  have hG2 : u ^ 64 = runningCoupling ε g lam R ^ 2 := by
    calc u ^ 64 = u ^ 64 * (s ^ 32 * runningCoupling ε g lam R) ^ 2 := by rw [hsg, one_pow, mul_one]
      _ = (s * u) ^ 64 * runningCoupling ε g lam R ^ 2 := by ring
      _ = _ := by rw [hsu, one_pow, one_mul]
  have haG : a ^ 2 * runningCoupling ε g lam R ≤ 1 := by
    calc _ ≤ (s ^ 4) ^ 2 * runningCoupling ε g lam R := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha has 2) hG.le
      _ = s ^ 8 * runningCoupling ε g lam R := by ring
      _ ≤ s ^ 32 * runningCoupling ε g lam R := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hG.le
      _ = 1 := hsg
  -- the series without its first two terms
  let t : Site → ℕ → ℝ := fun y n => ((2 * n - 2).factorial : ℝ)⁻¹ * logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k (2 * n - 2))
  let r : Site → ℝ := fun y => pairMoment (cutLaw ε g lam R 0) x y - fieldCov (cutLaw ε g lam R k) x y - covarianceFirstTerm ε g lam R k x y
  have hser (y : Site) (hy : y ∈ F) : HasSum (fun n => t y (n + 3)) (-r y) := by
    have h1 := (hasSum_nat_add_iff' 3).2 (Decaying.pair_series H.toDecaying hf0 hff hX12 x y hν (hmaj y hy) (isSource_of_finite hkf))
    have h2 := Decaying.pair_first H.toDecaying x y k
    have h3 := Decaying.pair_second H.toDecaying x y hkf
    have e : fieldCov (cutLaw ε g lam R k) x y - ∑ i ∈ range 3, (if 1 ≤ i then ((2 * i - 2).factorial : ℝ)⁻¹ * logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k (2 * i - 2)) else 0) = -r y := by
      simp only [sum_range_succ, range_zero, sum_empty, show ¬(1 ≤ 0) by norm_num, le_refl, one_le_two, ite_true, ite_false]
      rw [show 2 * 1 - 2 = 0 from rfl, show 2 * 2 - 2 = 2 from rfl, h2, h3, Nat.factorial_zero, Nat.factorial_two]
      simp only [r, covarianceFirstTerm]
      push_cast
      ring
    rw [e] at h1
    refine h1.congr_fun fun n => ?_
    rw [ite_eq_left (by omega)]
  set W := runningCoupling ε g lam R ^ 2 * (1 + a) ^ 16 * R ^ alphaExp ε with hW
  have hW0 : 0 ≤ W := by positivity
  have hterm (n : ℕ) (hn : 3 ≤ n) : ∑ y ∈ F, wt R x y ^ j * |t y n| ≤ (β₁ n + β₂ n) * W := by
    have hm : 2 + (2 * n - 2) = 2 * n := by omega
    have hfac : (0 : ℝ) < (2 * n - 2).factorial := by exact_mod_cast Nat.factorial_pos _
    have hfac1 : ((2 * n - 2).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
    have e : ∑ y ∈ F, wt R x y ^ j * |t y n| =
        ((2 * n - 2).factorial : ℝ)⁻¹ * ∑ y ∈ F, wt R x y ^ j * |logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k (2 * n - 2))| := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [t]
      rw [abs_mul, abs_of_pos (inv_pos.2 hfac)]
      ring
    rw [e]
    by_cases hnn : n < n₀
    · have h1 := WeakData.pair_term_le H hm x F hkf ha hk j
      have h2 : a ^ (2 * n - 2) * runningCoupling ε g lam R ^ (n - 1) ≤ runningCoupling ε g lam R ^ 2 * (1 + a) ^ 16 := by
        calc _ = (a ^ 2 * runningCoupling ε g lam R) ^ (n - 1) := by rw [mul_pow, ← pow_mul, show 2 * (n - 1) = 2 * n - 2 by omega]
          _ ≤ (a ^ 2 * runningCoupling ε g lam R) ^ 2 := pow_le_pow_of_le_one (by positivity) haG (by omega)
          _ = runningCoupling ε g lam R ^ 2 * a ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ha (by linarith) 4).trans (pow_le_pow_right₀ (by linarith) (by norm_num))) (by positivity)
      have h3 : β₁ n = |Cnk n (j + (2 * n - 2))| := ite_eq_left hnn
      calc _ ≤ ∑ y ∈ F, wt R x y ^ j * |logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k (2 * n - 2))| :=
            mul_le_of_le_one_left (sum_nonneg fun y _ => mul_nonneg (pow_nonneg (wt_pos hR x y).le _) (abs_nonneg _)) hfac1
        _ ≤ β₁ n * (a ^ (2 * n - 2) * runningCoupling ε g lam R ^ (n - 1)) * R ^ alphaExp ε := h1.trans_eq (by rw [h3]; ring)
        _ ≤ β₁ n * (runningCoupling ε g lam R ^ 2 * (1 + a) ^ 16) * R ^ alphaExp ε := by gcongr
        _ = β₁ n * W := by rw [hW]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hβ₂ n)) hW0
    · have hn3 : 64 + j ≤ n := not_lt.1 hnn
      set S := ∑ y ∈ F, |logZDeriv (cutLaw ε g lam R 0) (pairFamily x y k (2 * n - 2))| with hS
      have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
      have h1 := Decaying.pair_tail_le H.toDecaying hm (by omega) x (by linarith : 1 ≤ s) (M := 4 * s ^ 5) (by positivity) hF
        (fun z => (hk5 z).trans (mul_le_mul_of_nonneg_right (by linarith) hν.le)) hk0 hX12
      have h2 : (X / 12) ^ ((n : ℝ) / 2) ≤ u ^ (4 * n) := by
        calc _ ≤ (u ^ 8) ^ ((n : ℝ) / 2) := Real.rpow_le_rpow (div_nonneg hX0 (by norm_num)) (by linarith) (by positivity)
          _ = _ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast]
            congr 1
            push_cast
            ring
      have h4 : ((2 * n).factorial : ℝ) / n ≤ (2 * n).factorial := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ n by omega))
      have h5 : S ≤ (2 * n).factorial * u ^ (4 * n) * R ^ alphaExp ε := by
        have h6 : (s * R / 2) ^ 3 * (S * (4 * s ^ 5 * probeSize ε R) ^ 2) ≤ (2 * n).factorial * u ^ (4 * n) :=
          h1.trans (mul_le_mul h4 h2 (Real.rpow_nonneg (div_nonneg hX0 (by norm_num)) _) (Nat.cast_nonneg _))
        have h7 : 1 ≤ 2 * s ^ 13 := by linarith [one_le_pow₀ (n := 13) (by linarith : 1 ≤ s)]
        calc S ≤ S * (2 * s ^ 13) := le_mul_of_one_le_right hS0 h7
          _ = S * (2 * s ^ 13) * (probeSize ε R ^ 2 * (R ^ 3 * R ^ alphaExp ε)) := by rw [hν2, mul_one]
          _ = (s * R / 2) ^ 3 * (S * (4 * s ^ 5 * probeSize ε R) ^ 2) * R ^ alphaExp ε := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h6 hP.le
      have h8 (y : Site) (hy : y ∈ F) : wt R x y ^ j ≤ (2 * s) ^ j := by
        refine pow_le_pow_left₀ (wt_pos hR x y).le ?_ j
        rw [wt_eq]
        have := (div_le_iff₀ hR).2 (hF y hy)
        linarith
      have h9 : s ^ j * u ^ (4 * n) ≤ (1 / 4) ^ n * u ^ 64 := by
        obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 64 + j ≤ 2 * n by omega)
        calc _ = (s * u) ^ j * ((u ^ 2) ^ n * (u ^ 64 * u ^ i)) := by
              rw [show 4 * n = 2 * n + (64 + j + i) by omega, pow_add, pow_add, pow_add, pow_mul, mul_pow]
              ring
          _ ≤ 1 * ((1 / 4) ^ n * (u ^ 64 * 1)) := by
              rw [hsu, one_pow]
              have h10 : u ^ 2 ≤ 1 / 4 := by nlinarith
              have h11 : u ^ i ≤ 1 := pow_le_one₀ hu0.le (by linarith)
              gcongr
          _ = _ := by ring
      have h12 := factorial_le (show 1 ≤ n by omega)
      have h13 : runningCoupling ε g lam R ^ 2 * R ^ alphaExp ε ≤ W := by
        rw [hW]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))) hP.le
      calc _ ≤ ((2 * n - 2).factorial : ℝ)⁻¹ * ((2 * s) ^ j * S) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hfac).le
            rw [hS, mul_sum]
            exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (h8 y hy) (abs_nonneg _)
        _ ≤ ((2 * n - 2).factorial : ℝ)⁻¹ * ((2 * s) ^ j * ((2 * n).factorial * u ^ (4 * n) * R ^ alphaExp ε)) := by gcongr
        _ = 2 ^ j * (((2 * n - 2).factorial : ℝ)⁻¹ * (2 * n).factorial) * (s ^ j * u ^ (4 * n)) * R ^ alphaExp ε := by rw [mul_pow]; ring
        _ ≤ 2 ^ j * (2 * n : ℝ) ^ 2 * ((1 / 4) ^ n * u ^ 64) * R ^ alphaExp ε := by gcongr
        _ = β₂ n * (runningCoupling ε g lam R ^ 2 * R ^ alphaExp ε) := by rw [hG2]; ring
        _ ≤ β₂ n * W := mul_le_mul_of_nonneg_left h13 (hβ₂ n)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hβ₁ n)) hW0
  -- the sum over `y`, with signs
  let σ : Site → ℝ := fun y => if 0 ≤ -r y then 1 else -1
  have hσ (y : Site) : σ y * -r y = |r y| := by
    rw [← abs_neg (r y)]
    simp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  have hσ1 (y : Site) : |σ y| = 1 := by
    simp only [σ]
    split_ifs <;> simp
  have h1 : HasSum (fun n => ∑ y ∈ F, wt R x y ^ j * (σ y * t y (n + 3))) (∑ y ∈ F, wt R x y ^ j * |r y|) := by
    refine hasSum_sum fun y hy => ?_
    rw [← hσ y]
    exact ((hser y hy).mul_left _).mul_left _
  have h2 : Summable fun n => (β₁ (n + 3) + β₂ (n + 3)) * W := ((summable_nat_add_iff 3).2 hsum).mul_right W
  have key := tsum_of_norm_bounded (f := fun n => ∑ y ∈ F, wt R x y ^ j * (σ y * t y (n + 3))) h2.hasSum fun n => (norm_sum_le _ _).trans ((le_of_eq (sum_congr rfl fun y _ => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hσ1, one_mul, abs_of_nonneg (pow_nonneg (wt_pos hR x y).le _)])).trans (hterm (n + 3) (by omega)))
  rw [h1.tsum_eq, tsum_mul_right] at key
  exact (Real.le_norm_self _).trans key

end Phi44Eps.Proofs.SourceCov
