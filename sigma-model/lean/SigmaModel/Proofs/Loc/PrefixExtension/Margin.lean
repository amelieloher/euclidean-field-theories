module

public import SigmaModel.Statements.Loc.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! `LocPrefixExtension` and `LocFullPeriodMargin` (L2727–L2752, L2763).
The floor in (e.grid) controls the terminal level, and the remaining-stiffness relation
controls the growth of the remaining stiffness towards finer levels. -/

public section

open Real

namespace SigmaModel

private theorem two_pi_inv_le_two : (2 * π)⁻¹ ≤ (2 : ℝ) := by
  have := pi_gt_three
  exact (inv_le_iff_one_le_mul₀ (by positivity)).2 (by linarith)

private theorem denominator_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (n : ℝ) - 2 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem grid_log_bounds {n L : ℕ} {H β : ℝ}
    (hn : 3 ≤ n) (hL : 1 < (L : ℝ)) (hH : 2 ≤ H) (hβ : H ≤ β) :
    let N := gridTop n L H β
    (N : ℝ) * log L ≤ logLength n β - logLength n H ∧
      logLength n β - logLength n H < ((N : ℝ) + 1) * log L := by
  have hlog := log_pos hL
  have hbranch := two_pi_inv_le_two.trans hH
  have hΦ := (logLength_strictMonoOn hn).monotoneOn hbranch (hbranch.trans hβ) hβ
  dsimp [gridTop]
  exact ⟨(le_div_iff₀ hlog).1 (Nat.floor_le (div_nonneg (sub_nonneg.mpr hΦ) hlog.le)),
    (div_lt_iff₀ hlog).1 (Nat.lt_floor_add_one _)⟩

private theorem remaining_log_difference {n L i k : ℕ} {β B B' : ℝ}
    (hi : IsRemaining n β ((L : ℝ) ^ i) B)
    (hk : IsRemaining n β ((L : ℝ) ^ k) B') :
    logLength n B' - logLength n B = ((i : ℝ) - k) * log L := by
  rw [hi.2.2.2, hk.2.2.2, log_pow, log_pow]
  ring

private theorem remaining_decreases {n L i k : ℕ} {β B B' : ℝ}
    (hn : 3 ≤ n) (hL : 1 ≤ (L : ℝ)) (hik : i ≤ k)
    (hi : IsRemaining n β ((L : ℝ) ^ i) B)
    (hk : IsRemaining n β ((L : ℝ) ^ k) B') : B' ≤ B := by
  apply ((logLength_strictMonoOn hn).le_iff_le hk.2.2.1 hi.2.2.1).mp
  apply sub_nonpos.mp
  rw [remaining_log_difference hi hk]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hik)) (log_nonneg hL)

private theorem stepH_le_remaining {n L k : ℕ} {H β B : ℝ}
    (hn : 3 ≤ n) (hL : 1 < (L : ℝ)) (hH : 2 ≤ H) (hβ : H ≤ β)
    (hk : k ≤ gridTop n L H β) (hB : IsRemaining n β ((L : ℝ) ^ k) B) :
    stepH n L H (gridTop n L H β - k) ≤ B := by
  have hgrid := (grid_log_bounds hn hL hH hβ).1
  have hklog : ((gridTop n L H β - k : ℕ) : ℝ) * log L ≤
      logLength n B - logLength n H := by
    rw [Nat.cast_sub hk, hB.2.2.2, log_pow]
    linarith
  have hΦ : logLength n H ≤ logLength n B := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (gridTop n L H β - k)) (log_pos hL).le]
  have hHB := ((logLength_strictMonoOn hn).le_iff_le
    (two_pi_inv_le_two.trans hH) hB.2.2.1).mp hΦ
  have hlog := log_le_log (by linarith : 0 < H) hHB
  have hden := denominator_pos hn
  unfold logLength at hklog
  rw [← sub_div, le_div_iff₀ hden] at hklog
  unfold stepH stiffGamma
  have hπ : 0 < 2 * π := by positivity
  calc
    _ = H + (((gridTop n L H β - k : ℕ) : ℝ) * log L * ((n : ℝ) - 2)) / (2 * π) := by
      ring
    _ ≤ B := by
      rw [← le_sub_iff_add_le']
      apply (div_le_iff₀ hπ).2
      linarith only [hklog, hlog]

/-- The tangent bound for the logarithm, with freely chosen positive slope. -/
private theorem log_le_linear {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ a * x - 1 - log a := by
  have h := log_le_sub_one_of_pos (mul_pos ha hx)
  rw [log_mul ha.ne' hx.ne'] at h
  linarith

private theorem logLength_lower {n : ℕ} {B : ℝ} (hn : 3 ≤ n) (hB : 0 < B) :
    ((2 * π - 1) / ((n : ℝ) - 2)) * B ≤ logLength n B := by
  unfold logLength
  rw [div_mul_eq_mul_div, le_div_iff₀ (denominator_pos hn)]
  rw [div_mul_cancel₀ _ (denominator_pos hn).ne']
  linarith only [log_le_sub_one_of_pos hB]

theorem LocFullPeriodMargin.proof : LocFullPeriodMargin.Stmt := by
  intro n L hn hL H hH m _ Pper hP
  have hL' : 1 < (L : ℝ) := by exact_mod_cast hL
  have hl := log_pos hL'
  let c := (2 * π - 1) / ((n : ℝ) - 2)
  have hc : 0 < c := div_pos (by linarith [pi_gt_three]) (denominator_pos hn)
  let a := c / (2 * Pper)
  have ha : 0 < a := by positivity
  have hca : Pper * a = c / 2 := by dsimp [a]; field_simp
  let D := logLength n H + log L + Pper * (-1 - log a)
  refine ⟨max 2 (D / (c / 2)), lt_of_lt_of_le one_lt_two (le_max_left ..), ?_⟩
  intro β hβ i hi B hB hlarge t w ht hw
  have hB1 := (le_max_left 2 (D / (c / 2))).trans hlarge
  have hBpos : 0 < B := by linarith
  have hD := (div_le_iff₀ (half_pos hc)).1 ((le_max_right 2 _).trans hlarge)
  have hΦ : Pper * log B + logLength n H + log L ≤ logLength n B := by
    have hlin := mul_le_mul_of_nonneg_left (log_le_linear hBpos ha) hP.le
    rw [mul_sub, mul_sub, ← mul_assoc, hca] at hlin
    have hlow := logLength_lower hn hBpos
    dsimp [D] at hD
    linarith only [hlin, hlow, hD]
  have hpow : Pper * log B < ((gridTop n L H β - i : ℕ) : ℝ) * log L := by
    have hgrid := (grid_log_bounds hn hL' hH hβ).2
    rw [hB.2.2.2, log_pow] at hΦ
    rw [Nat.cast_sub hi]
    linarith
  have hil : i < gridTop n L H β := by
    by_contra! h
    have hz := Nat.sub_eq_zero_of_le h
    rw [hz, Nat.cast_zero, zero_mul] at hpow
    exact (not_lt_of_ge (mul_nonneg hP.le (log_nonneg (by linarith)))) hpow
  refine ⟨hil, le_rfl, ?_, ?_, ?_⟩
  · exact (dvd_mul_left _ _).trans ht.2.2
  · exact (dvd_mul_left _ _).trans hw.2.2
  · exact (log_le_log_iff (rpow_pos_of_pos hBpos _) (by positivity)).mp
      (by rw [log_rpow hBpos, log_pow]; exact hpow.le)

private theorem remaining_growth {n L i k : ℕ} {β B B' : ℝ}
    (hn : 3 ≤ n) (hL : 1 < (L : ℝ)) (hB : 1 ≤ B)
    (hi : IsRemaining n β ((L : ℝ) ^ i) B)
    (hk : IsRemaining n β ((L : ℝ) ^ k) B') :
    B' ≤ B + (((n : ℝ) - 2) * log L / (2 * π - 1)) * (i - k : ℕ) := by
  have hc : 0 < 2 * π - 1 := by linarith [pi_gt_three]
  by_cases hik : i ≤ k
  · simpa [Nat.sub_eq_zero_of_le hik] using remaining_decreases hn hL.le hik hi hk
  have hki : k ≤ i := by omega
  have hBB' := remaining_decreases hn hL.le hki hk hi
  have hBpos : 0 < B := by linarith
  have hB'pos := hBpos.trans_le hBB'
  have hlog : log B' - log B ≤ B' - B := by
    rw [← log_div hB'pos.ne' hBpos.ne']
    apply (log_le_sub_one_of_pos (div_pos hB'pos hBpos)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hBpos]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hBB') (sub_nonneg.mpr hB)]
  have hΦ := remaining_log_difference hi hk
  unfold logLength at hΦ
  rw [← sub_div, div_eq_iff (denominator_pos hn).ne', ← Nat.cast_sub hki] at hΦ
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hΦ, hlog]

private theorem side_divisor {L j k t : ℕ} (hL : 0 < L) (hk : k ≤ j) (ht : 0 < t)
    (hdiv : L ^ j ∣ t) :
    L ^ (j - k) ∣ t / L ^ k ∧ (L : ℝ) ^ (j - k) ≤ (t : ℝ) / (L : ℝ) ^ k := by
  obtain ⟨r, rfl⟩ := hdiv
  have hr : 1 ≤ r := by
    by_contra! h
    have : r = 0 := by omega
    simp [this] at ht
  have hsum : k + (j - k) = j := by omega
  have hpow : L ^ j = L ^ k * L ^ (j - k) := (congrArg (L ^ ·) hsum).symm.trans
    (pow_add L k (j - k))
  constructor
  · rw [hpow, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hL _)]
    exact dvd_mul_right (L ^ (j - k)) r
  · have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
    have hpow' : (L : ℝ) ^ j = (L : ℝ) ^ k * (L : ℝ) ^ (j - k) := by exact_mod_cast hpow
    rw [Nat.cast_mul, Nat.cast_pow, hpow', mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hL'.ne')]
    exact le_mul_of_one_le_right (pow_nonneg hL'.le _) (by exact_mod_cast hr)

private theorem stepM_bound {n L k : ℕ} {H U : ℝ}
    (hn : 3 ≤ n) (hl : 1 < (L : ℝ)) (hH : 2 ≤ H)
    (hU : stepH n L H k ≤ U) :
    (stepM n L H k : ℝ) ≤ 2 * U ^ 2 := by
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    positivity [denominator_pos hn, log_pos hl]
  have hh : 2 ≤ stepH n L H k :=
    hH.trans (le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _)))
  have hhpos : 0 < stepH n L H k := by linarith
  have hlog := log_le_sub_one_of_pos hhpos
  have hlogNonneg := log_nonneg (show 1 ≤ stepH n L H k by linarith)
  have hsq : log (stepH n L H k) ^ 2 ≤ U ^ 2 :=
    pow_le_pow_left₀ hlogNonneg (by linarith) _
  have hOne : 1 ≤ U ^ 2 := one_le_pow₀ (by linarith)
  unfold stepM
  linarith only [Nat.ceil_lt_add_one (sq_nonneg (log (stepH n L H k))), hsq, hOne]


private theorem lag_bound {B b l c a C₁ : ℝ} {d : ℕ}
    (hB : 1 ≤ B) (hb : exp 1 ≤ b) (hl : 0 < l)
    (ha : 0 < a) (hC : 0 < C₁)
    (ha₁ : C₁ * a ≤ 1 / (2 * l)) (ha₂ : C₁ * a * c ≤ 1)
    (hlarge : C₁ * (a * log 2 - 1 - log a) + 3 ≤ log B / (2 * l))
    (hub : b ≤ 2 * B * exp (c * d)) :
    ⌈C₁ * log (log b)⌉₊ + 2 ≤ ⌈log B / l⌉₊ + d := by
  have hbpos := (exp_pos 1).trans_le hb
  have hlogb : 1 ≤ log b := by simpa using log_le_log (exp_pos 1) hb
  have hlogU : log b ≤ log 2 + log B + c * d := by
    have he := log_le_log hbpos hub
    rw [log_mul (by positivity) (exp_ne_zero _), log_exp,
      log_mul two_ne_zero (by positivity)] at he
    exact he
  have hx : 0 ≤ C₁ * log (log b) := mul_nonneg hC.le (log_nonneg hlogb)
  have hLag : C₁ * log (log b) + 3 ≤ log B / l + (d : ℝ) := calc
    _ ≤ C₁ * (a * (log 2 + log B + c * d) - 1 - log a) + 3 := by
      have ht := log_le_linear (show 0 < log b by linarith) ha
      gcongr
      exact ht.trans (by gcongr)
    _ = C₁ * a * log B + (C₁ * a * c) * d + (C₁ * (a * log 2 - 1 - log a) + 3) := by
      ring
    _ ≤ 1 / (2 * l) * log B + (d : ℝ) + log B / (2 * l) := by
      have h₁ := mul_le_mul_of_nonneg_right ha₁ (log_nonneg hB)
      have h₂ := mul_le_mul_of_nonneg_right ha₂ (Nat.cast_nonneg (α := ℝ) d)
      linarith only [h₁, h₂, hlarge]
    _ = _ := by field_simp; ring
  have hceil := Nat.ceil_lt_add_one hx
  have hceil' := Nat.le_ceil (log B / l)
  have h : (⌈C₁ * log (log b)⌉₊ : ℝ) + 2 ≤ (⌈log B / l⌉₊ : ℝ) + (d : ℝ) := by
    linarith only [hLag, hceil, hceil']
  exact_mod_cast h

private theorem extension_budget {L B Q Pper D : ℝ} {i j k : ℕ}
    (hL : 1 < L) (hB : 1 < B) (hQ : 0 < Q) (hD : 0 < D)
    (hi : i ≤ j) (hk : k ≤ j) (hdepth : k ≤ i + ⌈log B / log L⌉₊)
    (hmargin : B ^ Pper ≤ L ^ (j - i))
    (hlarge : log D + Q * log 2 + log L ≤ (Pper - Q - 1) * log B) :
    D * (2 * B * exp ((log L / Q) * (i - k : ℕ))) ^ Q ≤ L ^ (j - k) := by
  have hl := log_pos hL
  have hBpos : 0 < B := by linarith
  have hU : 0 < 2 * B * exp ((log L / Q) * (i - k : ℕ)) := by positivity
  have hnat : (j - k) + (k - i) = (j - i) + (i - k) := by omega
  have hcast : ((j - k : ℕ) : ℝ) + (k - i : ℕ) = (j - i : ℕ) + (i - k : ℕ) := by
    exact_mod_cast hnat
  have hlogMargin := log_le_log (rpow_pos_of_pos hBpos Pper) hmargin
  rw [log_rpow hBpos, log_pow] at hlogMargin
  have hdepth' : ((k - i : ℕ) : ℝ) ≤ ⌈log B / log L⌉₊ := by
    exact_mod_cast (show k - i ≤ ⌈log B / log L⌉₊ by omega)
  have hce := Nat.ceil_lt_add_one (div_nonneg (log_pos hB).le hl.le)
  have hloss : ((k - i : ℕ) : ℝ) * log L ≤ log B + log L := by
    have h := mul_le_mul_of_nonneg_right (hdepth'.trans hce.le) hl.le
    rwa [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at h
  have hscale : Q * (log L / Q * (i - k : ℕ)) = log L * (i - k : ℕ) := by
    field_simp
  apply (log_le_log_iff (mul_pos hD (rpow_pos_of_pos hU _)) (by positivity)).mp
  rw [log_pow, log_mul hD.ne' (rpow_pos_of_pos hU _).ne', log_rpow hU,
    log_mul (by positivity) (exp_ne_zero _), log_exp,
    log_mul two_ne_zero hBpos.ne', mul_add, hscale]
  have hcast' := congrArg (fun z : ℝ => z * log L) hcast
  linarith only [hcast', hloss, hlogMargin, hlarge]

theorem LocPrefixExtension.proof : LocPrefixExtension.Stmt := by
  intro n L hn hL CL hCL P Dlog C H hC hH K C₁ hK hC₁ Pper hPper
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
  intro β hβ B b N s hrem i j t w ht hw hBi hm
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
