module

public import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.Derivatives.Pinned
import Phi44Eps.Proofs.S9.Derivatives.Terms
import Phi44Eps.Proofs.S9.TaylorSeries.Main
import Phi44Eps.Proofs.S9.TaylorSeries.Pairing
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Taylor series at a source of moderate amplitude

Paper `paper/phi44eps.tex`, lines 2879–2890 (proof of Proposition 9.4, "The series at `h'`"). The number `s = g_R^{-1/32}` is given by `s ≥ 1` and `s^{32} g_R = 1`, so all powers are natural powers of `s`. The source has
an amplitude of at most `s⁴` and vanishes outside the ball of radius `s R`, and the diameter of the points is at most `s R/4`. The terms of the order `n < 64 + N` are bounded by `WeakData.term_le`, the others by the theorem of Lee
and Yang (e.src.LY) and (e.src.fourth).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Derivatives

variable {c C ε : ℝ} {Cnk : ℕ → ℕ → ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- `a^{2n-ℓ} G^{n-1} ≤ (1+a)^{40} G^{⌈ℓ/2⌉-1}` if `a² G ≤ 1` (line 2889). -/
private theorem power_le {a G : ℝ} (ha : 0 ≤ a) (hG : 0 ≤ G) (haG : a ^ 2 * G ≤ 1) {l n : ℕ} (hl : 1 ≤ l) (hn : l ≤ 2 * n) :
    a ^ (2 * n - l) * G ^ (n - 1) ≤ G ^ ((l + 1) / 2 - 1) * (1 + a) ^ 40 := by
  set P := (l + 1) / 2 with hP
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show P ≤ n by omega)
  have h1 : a ^ (2 * P - l) ≤ (1 + a) ^ 40 :=
    (pow_le_pow_left₀ ha (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc _ = (a ^ 2 * G) ^ j * (a ^ (2 * P - l) * G ^ (P - 1)) := by
        rw [show 2 * n - l = 2 * j + (2 * P - l) by omega, show n - 1 = j + (P - 1) by omega]
        ring
    _ ≤ 1 * ((1 + a) ^ 40 * G ^ (P - 1)) :=
        mul_le_mul (pow_le_one₀ (by positivity) haG) (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity) zero_le_one
    _ = _ := by ring

/-- The bound (e.src.LY) for a cumulant with different entries. -/
private theorem leeYang_le (H : Decaying c C ε g lam R) {f : Field} (hf0 : ∀ z, 0 ≤ f z) (hff : f.support.Finite) (hX : -logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 4 => f) < 12)
    {l m n : ℕ} (hn : l + m = 2 * n) (hn2 : 2 ≤ n) {q : Fin l → Field} {k : Field} (hq : ∀ i z, |q i z| ≤ f z) (hk : ∀ z, |k z| ≤ f z) :
    |logZDeriv (cutLaw ε g lam R 0) (Sum.elim q fun _ : Fin m => k)| ≤
      (2 * n).factorial / n * (-logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 4 => f) / 12) ^ ((n : ℝ) / 2) := by
  have hμ := (H.facts (isSource_of_finite (q := 0) (by simp))).2.1
  have hcard : Fintype.card (Fin l ⊕ Fin m) = 2 * n := by simp [hn]
  have hf (z : Site) (hz : z ∉ hff.toFinset) : f z = 0 := by simpa using hz
  have h1 := TaylorSeries.abs_logZDeriv_le (k := Sum.elim q fun _ : Fin m => k) hμ (fun y => H.cumulant_nonneg (by simp [hcard]) (by omega) y) hf (by
    rintro (i | i) z
    · exact hq i z
    · exact hk z)
  have h2 : logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin l ⊕ Fin m => f) = logZDeriv (cutLaw ε g lam R 0) fun _ : Fin (2 * n) => f :=
    LogLaplace.jointCumulant_equiv (cutLaw ε g lam R 0) (Fintype.equivFinOfCardEq hcard) fun (_ : Fin (2 * n)) φ => fieldPairing f φ
  have h3 := (taylorSeriesAtZero ε H.eps5 g lam R H.param H.pos H.chi f hf0 hff hX).2.1 n hn2
  rw [TaylorSeries.tsum_signedCumulant_eq hμ hf, Fintype.card_fin] at h3
  rw [h2, hcard] at h1
  exact h1.trans h3

/-- `(2n)!/(2n-l)! ≤ (2n)^9` for `l ≤ 9`. -/
private theorem factorial_le {l m n : ℕ} (hn : l + m = 2 * n) (hn1 : 1 ≤ n) (hl : l ≤ 9) : (m.factorial : ℝ)⁻¹ * (2 * n).factorial ≤ (2 * n : ℝ) ^ 9 := by
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [inv_mul_le_iff₀ hm]
  have h1 := Nat.factorial_mul_descFactorial (show l ≤ 2 * n by omega)
  rw [show 2 * n - l = m by omega] at h1
  rw [← h1]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ hm.le
  have h2 : (2 * n).descFactorial l ≤ (2 * n) ^ 9 := (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) hl)
  exact_mod_cast h2

/-- **The series at a source of moderate amplitude** (lines 2879–2890). -/
theorem exists_series (hc : 0 ≤ c) (C : ℝ) (Cnk : ℕ → ℕ → ℝ) (l N : ℕ) (hl : l + 1 ≤ 9) :
    ∃ s₀ B : ℝ, 2 ≤ s₀ ∧ 0 ≤ B ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, WeakData c C Cnk ε g lam R → ∀ s : ℝ, s₀ ≤ s → s ^ 32 * runningCoupling ε g lam R = 1 →
      ∀ (a : ℝ), 0 ≤ a → a ≤ s ^ 4 → ∀ (x : Fin (l + 1) → Space) (q : Fin (l + 1) → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) → configDiam x / R ≤ s / 4 →
        ∀ h : Field, h.support.Finite → (∀ z, |h z| ≤ a * probeSize ε R * (1 + ‖siteToSpace z - x 0‖ / R)) → (∀ z, s * R < ‖siteToSpace z - x 0‖ → h z = 0) →
          |logZDeriv (cutLaw ε g lam R h) q| * (1 + configDiam x / R) ^ N ≤ B * (runningCoupling ε g lam R ^ ((l + 1 + 1) / 2 - 1) * (1 + a) ^ 40) := by
  let n₀ := 64 + N
  let β₁ : ℕ → ℝ := fun n => if n < n₀ then 3 ^ N * 2 ^ (2 * n - (l + 1)) * (27 * |Cnk n (2 * n - (l + 1) + N)|) else 0
  let β₂ : ℕ → ℝ := fun n => (2 * n : ℝ) ^ 9 * (1 / 4) ^ n
  have hβ₁ (n : ℕ) : 0 ≤ β₁ n := by
    simp only [β₁]
    split_ifs <;> positivity
  have hβ₂ (n : ℕ) : 0 ≤ β₂ n := by positivity
  have hsum : Summable fun n => β₁ n + β₂ n := by
    refine (summable_of_ne_finset_zero (s := range n₀) fun n hn => ite_eq_right (by simpa using hn)).add ?_
    refine ((summable_pow_mul_geometric_of_norm_lt_one 9 (r := (1 / 4 : ℝ)) (by norm_num)).mul_left (2 ^ 9)).congr fun n => ?_
    simp only [β₂]
    ring
  set C' := 27 * C * 11 ^ 4 * 8 with hC'
  refine ⟨max 2 |C'|, ∑' n, (β₁ n + β₂ n), le_max_left _ _, tsum_nonneg fun n => add_nonneg (hβ₁ n) (hβ₂ n), fun {ε g lam R} H s hs hsg a ha has x q hq hdiam h hhf hh hh0 => ?_⟩
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  set G := runningCoupling ε g lam R with hGdef
  have hG := H.coupling_pos
  have hG1 := H.coupling_le
  have hT0 : 0 ≤ configDiam x / R := div_nonneg (configDiam_nonneg x) hR.le
  -- the majorant of the source and of the probes
  set f := ballSource ε R (x 0) (2 * s) (11 * s ^ 5) with hf
  have hf0 : ∀ z, 0 ≤ f z := ballSource_nonneg hR _ _ (by positivity)
  have hff : f.support.Finite := ballSource_finite hR _ (by linarith) _
  have hmaj (z : Site) : |h z| + ∑ i, |q i z| ≤ f z := by
    by_cases hz : ‖siteToSpace z - x 0‖ ≤ 2 * s * R
    · rw [hf, ballSource_eq hz]
      have h1 : |h z| ≤ 2 * s ^ 5 * probeSize ε R := by
        by_cases hz' : s * R < ‖siteToSpace z - x 0‖
        · rw [hh0 z hz', abs_zero]
          positivity
        · have h2 : ‖siteToSpace z - x 0‖ / R ≤ s := (div_le_iff₀ hR).2 (not_lt.1 hz')
          calc _ ≤ a * probeSize ε R * (1 + ‖siteToSpace z - x 0‖ / R) := hh z
            _ ≤ s ^ 4 * probeSize ε R * (2 * s) := mul_le_mul (mul_le_mul_of_nonneg_right has hν.le) (by linarith) (by positivity) (by positivity)
            _ = _ := by ring
      have h3 : ∑ i, |q i z| ≤ 9 * s ^ 5 * probeSize ε R := by
        calc _ ≤ ∑ _i : Fin (l + 1), probeSize ε R := sum_le_sum fun i _ => (hq i).1 z
          _ = ((l + 1 : ℕ) : ℝ) * probeSize ε R := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 9 * probeSize ε R := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hν.le
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith))) hν.le
      linarith
    · have hz1 := not_le.1 hz
      have h1 : h z = 0 := hh0 z (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hR.le) hz1)
      have h2 (i : Fin (l + 1)) : q i z = 0 := (hq i).2 z (by
        have h3 := norm_sub_le_norm_sub_add_norm_sub (siteToSpace z) (x i) (x 0)
        have h4 := norm_sub_le_configDiam x i 0
        have h5 := (div_le_iff₀ hR).1 hdiam
        nlinarith)
      simp only [h1, h2, abs_zero, sum_const_zero, add_zero]
      exact hf0 z
  have hmajq (i : Fin (l + 1)) (z : Site) : |q i z| ≤ f z :=
    (single_le_sum (f := fun i => |q i z|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hmaj z))
  have hmajh (z : Site) : |h z| ≤ f z := (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)).trans (hmaj z)
  -- its fourth cumulant
  set X := -logZDeriv (cutLaw ε g lam R 0) (fun _ : Fin 4 => f) with hXdef
  set u := s⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hs0
  have hsu : s * u = 1 := mul_inv_cancel₀ hs0.ne'
  have hX8 : X ≤ u ^ 8 := by
    have h1 : X ≤ 27 * C * (11 * s ^ 5) ^ 4 * (2 * s) ^ 3 * G :=
      (neg_le_abs _).trans (H.fourth_le hc (x 0) (by linarith) (by positivity))
    have h2 : C' ≤ s := (le_abs_self _).trans ((le_max_right _ _).trans hs)
    calc X ≤ 27 * C * (11 * s ^ 5) ^ 4 * (2 * s) ^ 3 * G := h1
      _ = C' * (s ^ 23 * G) * (s * u) ^ 9 := by rw [hsu, hC']; ring
      _ = C' * u ^ 9 * (s ^ 32 * G) := by ring
      _ ≤ s * u ^ 9 := by rw [hsg, mul_one]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = u ^ 8 * (s * u) := by ring
      _ = _ := by rw [hsu, mul_one]
  have hu2 : u ≤ 1 / 2 := by rw [hu, one_div]; exact inv_anti₀ two_pos hs2
  have hu1 : u ^ 8 ≤ 1 := pow_le_one₀ hu0.le (by linarith)
  have hX12 : X < 12 := by linarith
  obtain ⟨hX0, -, hser⟩ := taylorSeriesAtZero ε H.eps5 g lam R H.param hR H.chi f hf0 hff hX12
  have hX0' : 0 ≤ X / 12 := div_nonneg hX0 (by norm_num)
  have hsum1 := (hser (l + 1) h q (by omega) hmaj).2.mul_right ((1 + configDiam x / R) ^ N)
  -- the powers of `s`
  have hT : (1 + configDiam x / R) ^ N ≤ s ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
  have hG4 : u ^ 128 = G ^ 4 := by
    calc u ^ 128 = u ^ 128 * (s ^ 32 * G) ^ 4 := by rw [hsg, one_pow, mul_one]
      _ = (s * u) ^ 128 * G ^ 4 := by ring
      _ = _ := by rw [hsu, one_pow, one_mul]
  have hP4 : G ^ 4 ≤ G ^ ((l + 1 + 1) / 2 - 1) := pow_le_pow_of_le_one hG.le hG1 (by omega)
  have haG : a ^ 2 * G ≤ 1 := by
    calc a ^ 2 * G ≤ (s ^ 4) ^ 2 * G := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha has 2) hG.le
      _ = s ^ 8 * G := by ring
      _ ≤ s ^ 32 * G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hG.le
      _ = 1 := hsg
  set W := G ^ ((l + 1 + 1) / 2 - 1) * (1 + a) ^ 40 with hW
  have hW0 : 0 ≤ W := by positivity
  have hterm (n : {n : ℕ // 1 ≤ n ∧ l + 1 ≤ 2 * n}) :
      ‖((2 * n.1 - (l + 1)).factorial : ℝ)⁻¹ * logZDeriv (cutLaw ε g lam R 0) (Sum.elim q fun _ : Fin (2 * n.1 - (l + 1)) => h) * (1 + configDiam x / R) ^ N‖ ≤
        (β₁ n.1 + β₂ n.1) * W := by
    obtain ⟨n, hn1, hn2⟩ := n
    set m := 2 * n - (l + 1) with hm
    have hnm : l + 1 + m = 2 * n := by omega
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hfac1 : (m.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos m)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hfac), abs_of_nonneg (by positivity : 0 ≤ (1 + configDiam x / R) ^ N)]
    by_cases hnn : n < n₀
    · have h1 := H.term_le hnm ha hq hhf hh N
      have h2 := power_le ha hG.le haG (l := l + 1) (by omega) hn2
      have h3 : β₁ n = 3 ^ N * 2 ^ m * (27 * |Cnk n (m + N)|) := ite_eq_left hnn
      calc _ ≤ |logZDeriv (cutLaw ε g lam R 0) (Sum.elim q fun _ : Fin m => h)| * (1 + configDiam x / R) ^ N :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hfac1) (by positivity)
        _ ≤ β₁ n * (a ^ m * G ^ (n - 1)) := h1.trans_eq (by rw [h3, mul_pow]; ring)
        _ ≤ β₁ n * W := mul_le_mul_of_nonneg_left h2 (hβ₁ n)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hβ₂ n)) hW0
    · have hn3 : 64 + N ≤ n := not_lt.1 hnn
      have h1 := leeYang_le H.toDecaying hf0 hff hX12 hnm (by omega) hmajq hmajh
      have h2 : (X / 12) ^ ((n : ℝ) / 2) ≤ u ^ (4 * n) := by
        calc _ ≤ (u ^ 8) ^ ((n : ℝ) / 2) := Real.rpow_le_rpow hX0' (by linarith) (by positivity)
          _ = _ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast]
            congr 1
            push_cast
            ring
      have h3 : u ^ (4 * n) ≤ (1 / 4) ^ n * (u ^ 128 * u ^ N) := by
        calc u ^ (4 * n) = (u ^ 2) ^ n * u ^ (2 * n) := by ring
          _ ≤ (1 / 4) ^ n * u ^ (128 + N) := by
              refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ n) (pow_le_pow_of_le_one hu0.le (by linarith) (by omega)) (by positivity) (by positivity)
              nlinarith
          _ = _ := by rw [pow_add]
      have h4 : ((2 * n).factorial : ℝ) / n ≤ (2 * n).factorial := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hn1)
      have h5 := factorial_le hnm hn1 hl
      calc _ ≤ (m.factorial : ℝ)⁻¹ * ((2 * n).factorial * ((1 / 4) ^ n * (u ^ 128 * u ^ N))) * s ^ N := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans ?_) (inv_pos.2 hfac).le) hT (by positivity) (by positivity)
            exact mul_le_mul h4 (h2.trans h3) (Real.rpow_nonneg hX0' _) (Nat.cast_nonneg _)
        _ = (m.factorial : ℝ)⁻¹ * (2 * n).factorial * (1 / 4) ^ n * u ^ 128 * (s * u) ^ N := by ring
        _ ≤ β₂ n * G ^ 4 := by
            rw [hsu, one_pow, mul_one, hG4]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (by positivity)) (by positivity)
        _ ≤ β₂ n * W := mul_le_mul_of_nonneg_left (hP4.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))) (hβ₂ n)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hβ₁ n)) hW0
  have hs3 : Summable fun n : {n : ℕ // 1 ≤ n ∧ l + 1 ≤ 2 * n} => (β₁ n.1 + β₂ n.1) * W := (hsum.comp_injective Subtype.val_injective).mul_right W
  have key := tsum_of_norm_bounded hs3.hasSum hterm
  rw [hsum1.tsum_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + configDiam x / R) ^ N)] at key
  refine key.trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (tsum_comp_le_tsum_of_inj hsum (fun n => add_nonneg (hβ₁ n) (hβ₂ n)) Subtype.val_injective) hW0

end Phi44Eps.Proofs.Derivatives
