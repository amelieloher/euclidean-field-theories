module

public import SigmaModel.Statements.Loc.Printed
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
import all SigmaModel.Proofs.Loc.PrefixExtension.Margin

/-! `LocPrefixUniform.Stmt`. The argument is that of `LocPrefixExtension.proof`, whose threshold
contains neither `H` nor the cutoffs; its private estimates are used. -/

public section

open Real

namespace SigmaModel

theorem LocPrefixUniform.proof : LocPrefixUniform.Stmt := by
  intro n L hn hL CL hCL C hC K C₁ hK hC₁ Pper hPper
  have hL' : 1 < (L : ℝ) := by exact_mod_cast hL
  let l := log (L : ℝ)
  have hl : 0 < l := log_pos hL'
  let Q := max K 2
  have hQ₂ : 2 ≤ Q := le_max_right ..
  have hKQ : K ≤ Q := le_max_left ..
  have hQ : 0 < Q := by linarith
  have hgap : 0 < Pper - Q - 1 := by dsimp [Q]; rw [max_def]; split <;> linarith
  let c := l / Q
  have hc : 0 < c := div_pos hl hQ
  let A := ((n : ℝ) - 2) * l / (2 * π - 1)
  let a := min (1 / (2 * l * C₁)) (1 / (c * C₁))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have ha₁ : C₁ * a ≤ 1 / (2 * l) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * l)).2
    have h := (le_div_iff₀ (by positivity : 0 < 2 * l * C₁)).1 (min_le_left
      (1 / (2 * l * C₁)) (1 / (c * C₁)))
    linarith only [h]
  have ha₂ : C₁ * a * c ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos hc hC₁)).1 (min_le_right
      (1 / (2 * l * C₁)) (1 / (c * C₁)))
    linarith only [h]
  let D := max 1 (2 * CL)
  have hD : 1 ≤ D := le_max_left ..
  let T := max (2 * l * (C₁ * (a * log 2 - 1 - log a) + 3))
    ((log D + Q * log 2 + l) / (Pper - Q - 1))
  let B₀ := max (2 + C + exp 1) (max (A / (2 * c)) (exp T))
  have hB₀ : 2 + C + exp 1 ≤ B₀ := le_max_left ..
  refine ⟨B₀, by linarith [exp_pos 1], ?_⟩
  intro P Dlog H hH β hβ B b N s hrem i j t w ht hw hBi hm
  obtain ⟨hij, hjN, htd, hwd, hm⟩ := hm
  have hBi' : 1 < B i := by linarith [hB₀.trans hBi, exp_pos 1]
  have hBiPos : 0 < B i := by linarith
  have hCB : C ≤ B i := by linarith [hB₀.trans hBi, exp_pos 1]
  have hA : A ≤ 2 * B i * c := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * c)).1
      ((le_max_left (A / (2 * c)) (exp T)).trans ((le_max_right _ _).trans hBi))
    linarith only [h]
  have hT : T ≤ log (B i) := by
    have h := log_le_log (exp_pos T) ((le_max_right (A / (2 * c)) (exp T)).trans
      ((le_max_right _ _).trans hBi))
    rwa [log_exp] at h
  have hLag : C₁ * (a * log 2 - 1 - log a) + 3 ≤ log (B i) / (2 * l) :=
    (le_div_iff₀ (by positivity : 0 < 2 * l)).2
      (by have := (le_max_left _ _ : 2 * l * _ ≤ T).trans hT; linarith only [this])
  have hBudget : log D + Q * log 2 + l ≤ (Pper - Q - 1) * log (B i) := by
    have h := (div_le_iff₀ hgap).1 ((le_max_right _ _).trans hT)
    linarith only [h]
  -- Use one power of the margin to pay for the extension length.
  let lag := ⌈log (B i) / l⌉₊
  have hlag : lag ≤ j - i := by
    apply Nat.ceil_le.2
    apply (div_le_iff₀ hl).2
    have h := log_le_log (rpow_pos_of_pos hBiPos Pper) hm
    rw [log_rpow hBiPos, log_pow] at h
    exact (le_mul_of_one_le_left (log_pos hBi').le (by linarith)).trans h
  let J := i + lag
  have hJ : J ≤ j := by dsimp [J]; omega
  have hiN : i ≤ N := hij.le.trans hjN
  have hub : ∀ k ≤ J, B k + C ≤ 2 * B i * exp (c * (i - k : ℕ)) := by
    intro k hk
    have hg := remaining_growth hn hL' hBi'.le (hrem i hiN).1
      (hrem k (hk.trans (hJ.trans hjN))).1
    calc
      _ ≤ 2 * B i + (2 * B i * c) * (i - k : ℕ) := by
        have hh := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) (i - k))
        linarith only [hg, hh, hCB]
      _ = (2 * B i) * (c * (i - k : ℕ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
  refine ⟨J, hJ, ?_, ?_⟩
  · intro k hk
    have hkJ : k ≤ J := hk.trans (Nat.le_add_right _ _)
    have hBk := remaining_decreases hn hL'.le hk
      (hrem k (hk.trans hiN)).1 (hrem i hiN).1
    have hb := abs_le.mp (hrem k (hk.trans hiN)).2
    have hb₀ : exp 1 ≤ b k := by linarith [hB₀.trans hBi]
    have hbU : b k ≤ 2 * B i * exp (c * (i - k : ℕ)) := by linarith [hub k hkJ]
    have h := lag_bound hBi'.le hb₀ hl ha hC₁ ha₁ ha₂ hLag hbU
    dsimp [J, lag]
    omega
  · intro k hk
    have hkN : k ≤ N := hk.trans (hJ.trans hjN)
    have hkJ := hk.trans hJ
    obtain ⟨htd', hts⟩ := side_divisor (by omega : 0 < L) hkJ (by omega : 0 < t) htd
    obtain ⟨hwd', hws⟩ := side_divisor (by omega : 0 < L) hkJ (by omega : 0 < w) hwd
    let U := 2 * B i * exp (c * (i - k : ℕ))
    have hU : 1 ≤ U := by
      have he := one_le_exp (show 0 ≤ c * (i - k : ℕ) by positivity)
      exact (show 1 ≤ 2 * B i by linarith).trans (le_mul_of_one_le_right (by positivity) he)
    have hbud : D * U ^ Q ≤ (L : ℝ) ^ (j - k) :=
      extension_budget hL' hBi' hQ (by linarith) hij.le hkJ hk hm hBudget
    have hBk : 0 ≤ B k := (inv_pos.mpr (by positivity : 0 < 2 * π)).le.trans
      (hrem k hkN).1.2.2.1
    have habs : |b k| ≤ U := by
      calc
        _ = |b k - B k + B k| := by rw [sub_add_cancel]
        _ ≤ |b k - B k| + |B k| := abs_add_le ..
        _ ≤ U := by rw [abs_of_nonneg hBk]; linarith [hub k hk, (hrem k hkN).2]
    have hbK : b k ^ K ≤ D * U ^ Q := calc
      _ ≤ |b k ^ K| := le_abs_self _
      _ ≤ |b k| ^ K := abs_rpow_le_abs_rpow ..
      _ ≤ U ^ K := rpow_le_rpow (abs_nonneg _) habs hK.le
      _ ≤ U ^ Q := rpow_le_rpow_of_exponent_le hU hKQ
      _ ≤ D * U ^ Q := le_mul_of_one_le_left (by positivity) hD
    have hstep := stepH_le_remaining hn hL' hH hβ hkN (hrem k hkN).1
    have hBkU : B k ≤ U := (le_add_of_nonneg_right hC).trans (hub k hk)
    have hM := stepM_bound hn hL' hH (hstep.trans hBkU)
    have hsize : CL * (s.M k) ≤ D * U ^ Q := calc
      _ ≤ (2 * CL) * U ^ 2 := by
        change CL * (stepM n L H (N - k) : ℝ) ≤ _
        have hh := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ CL)
        linarith only [hh]
      _ ≤ D * U ^ Q := by
        rw [← rpow_natCast U 2]
        exact mul_le_mul (le_max_right ..) (rpow_le_rpow_of_exponent_le hU hQ₂)
          (by positivity) (by linarith)
    exact ⟨htd', hwd', hbK.trans hbud, hsize.trans (hbud.trans hts),
      hsize.trans (hbud.trans hws)⟩

end SigmaModel
