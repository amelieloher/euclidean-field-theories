module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Defs.Spin.Window
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The two sums of `CalScalarRelative`, P2:L5072–5087

The defect at the level i is weighted by the quotient of the products at i and j. Below twice the
long lag the short bound is used, where all strengths are comparable to the strength at j; the
geometric terms sum and the squared terms are polylogarithmically many. Above it the long bound
with N = A + 3 is summable against the harmonic growth of the strengths. The first undoing of the
cutoff costs a power of β times exp(-κ β).
-/

public section

namespace SigmaModel.CalScalarRelative

open Cal

theorem spinNoise_nonneg (b : ℝ) : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- Comparison of the noise of two comparable strengths. -/
theorem spinNoise_le_mul {K x z : ℝ} (hK : 0 ≤ K) (hx : 0 < x) (hz : 0 < z)
    (h : x ≤ K ^ 2 * z) : spinNoise z ≤ K * spinNoise x := by
  have h1 : Real.sqrt x ≤ K * Real.sqrt z := by
    rw [Real.sqrt_le_left (mul_nonneg hK (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt hz.le]
    exact h
  unfold spinNoise
  rw [← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.sqrt_pos.mpr hz) (Real.sqrt_pos.mpr hx), one_mul]
  exact h1

/-- The square of the logarithmic scale is at most a multiple of the square root. -/
theorem logScale_sq_le {x : ℝ} (hx : 0 ≤ x) : logScale x ^ 2 ≤ 16 * Real.sqrt (2 + x) := by
  have h2 : (1 : ℝ) ≤ 2 + x := by linarith
  set q : ℝ := Real.sqrt (Real.sqrt (2 + x)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hq2 : q ^ 2 = Real.sqrt (2 + x) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hlog : Real.log (2 + x) = 4 * Real.log q := by
    rw [hq, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by linarith)]
    ring
  have h0 : 0 ≤ Real.log (2 + x) := Real.log_nonneg h2
  have h1 : Real.log (2 + x) ≤ 4 * q := by
    rw [hlog]
    linarith [Real.log_le_sub_one_of_pos hq0]
  unfold logScale
  rw [← hq2]
  nlinarith

theorem longLag_le {x : ℝ} (hx : 0 ≤ x) : (longLag x : ℝ) ≤ 16 * Real.sqrt (2 + x) + 1 := by
  unfold longLag
  refine (Nat.ceil_lt_add_one (sq_nonneg _)).le.trans ?_
  linarith [logScale_sq_le hx]

theorem longLag_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : longLag x ≤ longLag y := by
  unfold longLag logScale
  refine Nat.ceil_mono (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) ?_ 2)
  exact Real.log_le_log (by linarith) (by linarith)

/-- A lag below twice the long lag at the lower level is at most a multiple of the depth. -/
theorem short_lag_le {K y m b : ℝ} (hK : 1 ≤ K) (hy : 2 ≤ y) (hm : 0 ≤ m)
    (hb : b ≤ K * (y + m)) (hlag : m ≤ 32 * Real.sqrt (2 + b) + 2) :
    m ≤ (512 * K + 515) * y := by
  have h1 : 2 + b ≤ (K + 1) * (y + m) := by nlinarith
  have h2 : 32 * Real.sqrt (2 + b) ≤ (y + m) / 2 + 512 * (K + 1) := by
    have h3 : Real.sqrt (2 + b) ≤ Real.sqrt (K + 1) * Real.sqrt (y + m) := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt h1
    have h4 : Real.sqrt (K + 1) ^ 2 = K + 1 := Real.sq_sqrt (by linarith)
    have h5 : Real.sqrt (y + m) ^ 2 = y + m := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt (y + m) - 32 * Real.sqrt (K + 1))]
  nlinarith

/-- Twice the long lag at a comparable strength, times the noise, is bounded. -/
theorem two_longLag_mul_noise_le {Θ b : ℝ} (hΘ : 0 ≤ Θ) (hb : 1 ≤ b) :
    ((2 * longLag (Θ * b) : ℕ) : ℝ) * spinNoise b ≤ 32 * Real.sqrt (2 + Θ) + 2 := by
  have hb0 : 0 ≤ b := by linarith
  have h1 := longLag_le (mul_nonneg hΘ hb0)
  have h2 : Real.sqrt (2 + Θ * b) ≤ Real.sqrt (2 + Θ) * Real.sqrt b := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr hb
  unfold spinNoise
  rw [← div_eq_mul_inv, div_le_iff₀ (lt_of_lt_of_le one_pos h3), Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

/-- One term above twice the long lag: y is the depth at the upper level and m the lag. -/
theorem long_term_le {A Cr Cl K y m bi bj b' ρ r : ℝ} (hA : 0 < A) (hCr : 0 ≤ Cr)
    (hCl : 0 ≤ Cl) (hK : 1 ≤ K) (hy : 2 ≤ y) (hm : 0 ≤ m) (hbj : 1 ≤ bj)
    (hbjup : bj ≤ K * y) (hb' : 1 ≤ b') (hb'low : (y + m) / K ≤ b') (hbi : 0 ≤ bi)
    (hbib : bi ≤ 2 * b') (hr0 : 0 ≤ r) (hρ : ρ ≤ Cr * (bi / bj) ^ A)
    (hr : r ≤ Cl * b' ^ (-(A + 3))) :
    ρ * r ≤ Cr * Cl * 2 ^ A * K ^ 4 * spinNoise bj * (m + 1) ^ (-(5 / 2 : ℝ)) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have hbj0 : 0 < bj := one_pos.trans_le hbj
  have hb'0 : 0 < b' := one_pos.trans_le hb'
  have hym : 0 < y + m := by linarith
  have h1 : (bi / bj) ^ A ≤ 2 ^ A * b' ^ A := by
    rw [← Real.mul_rpow zero_le_two hb'0.le]
    exact Real.rpow_le_rpow (div_nonneg hbi hbj0.le) ((div_le_self hbi hbj).trans hbib) hA.le
  have h2 : b' ^ A * b' ^ (-(A + 3)) = b' ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_add hb'0]
    ring_nf
  have h3 : b' ^ (-(3 : ℝ)) ≤ K ^ 3 * (y + m) ^ (-(3 : ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (div_pos hym hK0) hb'low (by norm_num)).trans
      (le_of_eq ?_)
    rw [Real.div_rpow hym.le hK0.le, Real.rpow_neg hK0.le, div_inv_eq_mul, mul_comm]
    norm_num
  have h4 : (y + m) ^ (-(3 : ℝ)) ≤ y ^ (-(1 / 2 : ℝ)) * (m + 1) ^ (-(5 / 2 : ℝ)) := by
    have e : (y + m) ^ (-(3 : ℝ)) = (y + m) ^ (-(1 / 2 : ℝ)) * (y + m) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add hym]
      norm_num
    rw [e]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num))
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
      (Real.rpow_nonneg hym.le _) (Real.rpow_nonneg (by linarith) _)
  have h5 : y ^ (-(1 / 2 : ℝ)) ≤ K * spinNoise bj := by
    have e : y ^ (-(1 / 2 : ℝ)) = spinNoise y := by
      unfold spinNoise
      rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]
    rw [e]
    exact spinNoise_le_mul hK0.le hbj0 (by linarith)
      (hbjup.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) (by linarith)))
  calc ρ * r ≤ (Cr * (bi / bj) ^ A) * (Cl * b' ^ (-(A + 3))) :=
        mul_le_mul hρ hr hr0 (mul_nonneg hCr (Real.rpow_nonneg (div_nonneg hbi hbj0.le) _))
    _ ≤ (Cr * (2 ^ A * b' ^ A)) * (Cl * b' ^ (-(A + 3))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCr)
          (mul_nonneg hCl (Real.rpow_nonneg hb'0.le _))
    _ = Cr * Cl * 2 ^ A * b' ^ (-(3 : ℝ)) := by
        rw [← h2]
        ring
    _ ≤ Cr * Cl * 2 ^ A * (K ^ 3 * ((K * spinNoise bj) * (m + 1) ^ (-(5 / 2 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right h5
          (Real.rpow_nonneg (by positivity) _))) (by positivity)
    _ = Cr * Cl * 2 ^ A * K ^ 4 * spinNoise bj * (m + 1) ^ (-(5 / 2 : ℝ)) := by ring

/-- One term where the strengths at the two levels are comparable. -/
theorem short_term_le {A Cr Cs K Θ bi bj b' ρ r : ℝ} {L m : ℕ} (hA : 0 < A) (hCr : 0 ≤ Cr)
    (hCs : 0 ≤ Cs) (hK : 0 ≤ K) (hL : 2 ≤ L) (hbj : 0 < bj) (hb' : 0 < b')
    (hb'low : bj ≤ K ^ 2 * b') (hb'up : b' ≤ Θ * bj) (hbi : 0 ≤ bi) (hbib : bi ≤ 2 * b')
    (hr0 : 0 ≤ r) (hρ : ρ ≤ Cr * (bi / bj) ^ A)
    (hr : r ≤ Cs * (spinNoise b' / (L : ℝ) ^ m + spinNoise b' ^ 2)) :
    ρ * r ≤ Cr * (2 * Θ) ^ A * Cs * K * spinNoise bj * (1 / 2) ^ m +
      Cr * (2 * Θ) ^ A * Cs * K ^ 2 * spinNoise bj ^ 2 := by
  have hΘ : 0 ≤ Θ := by
    by_contra h
    linarith [mul_neg_of_neg_of_pos (not_le.mp h) hbj]
  have hg0 := spinNoise_nonneg bj
  have hbiΘ : bi / bj ≤ 2 * Θ := by
    rw [div_le_iff₀ hbj]
    linarith
  have hgg : spinNoise b' ≤ K * spinNoise bj := spinNoise_le_mul hK hbj hb' hb'low
  have hpow : spinNoise b' / (L : ℝ) ^ m ≤ (K * spinNoise bj) * (1 / 2) ^ m := by
    rw [div_eq_mul_inv, ← inv_pow, one_div]
    refine mul_le_mul hgg (pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_ m)
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) (mul_nonneg hK hg0)
    exact inv_anti₀ two_pos (by exact_mod_cast hL)
  have h1 : ρ ≤ Cr * (2 * Θ) ^ A := hρ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hbi hbj.le) hbiΘ hA.le) hCr)
  have h2 : r ≤ Cs * ((K * spinNoise bj) * (1 / 2) ^ m + (K * spinNoise bj) ^ 2) :=
    hr.trans (mul_le_mul_of_nonneg_left
      (add_le_add hpow (pow_le_pow_left₀ (spinNoise_nonneg _) hgg 2)) hCs)
  refine (mul_le_mul h1 h2 hr0 (mul_nonneg hCr (Real.rpow_nonneg (by positivity) _))).trans
    (le_of_eq ?_)
  ring

/-- Adding the three kinds of terms over the lags. -/
theorem sum_lags_le {a b c g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (j N : ℕ) :
    ∑ m ∈ Finset.range j, (a * g * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) + b * g * (1 / 2) ^ m +
        (if m < N then c * g ^ 2 else 0)) ≤
      a * g * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ))) + b * g * 2 + (N : ℝ) * (c * g ^ 2) := by
  have hsum : Summable fun m : ℕ => ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
    have h := (Real.summable_nat_rpow (p := -(5 / 2 : ℝ))).mpr (by norm_num)
    have h' := (summable_nat_add_iff 1).mpr h
    simpa only [Nat.cast_add_one] using h'
  have h1 : ∑ m ∈ Finset.range j, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) ≤
      ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) :=
    hsum.sum_le_tsum _ fun m _ => Real.rpow_nonneg (by positivity) _
  have h2 : ∑ m ∈ Finset.range j, (1 / 2 : ℝ) ^ m ≤ 2 := sum_geometric_two_le j
  have h3 : ∑ m ∈ Finset.range j, (if m < N then c * g ^ 2 else 0) ≤ (N : ℝ) * (c * g ^ 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc (sq_nonneg _))
    have h : (Finset.range j).filter (fun m => m < N) ⊆ Finset.range N := fun m hm =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
    exact_mod_cast (Finset.card_le_card h).trans (Finset.card_range N).le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hg))
    (mul_le_mul_of_nonneg_left h2 (mul_nonneg hb hg))) h3

/-- The sum of the weighted defects, P2:L5083–5087. The constant is chosen before the block
length, the large strength, the number of levels and the strengths. -/
theorem sum_le {A Cr Cs Cl K : ℝ} (hA : 0 < A) (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs) (hCl : 0 ≤ Cl)
    (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ H : ℝ, 2 ≤ H → ∀ (J : ℕ) (b : ℕ → ℝ),
      (∀ i ≤ J, 1 ≤ b i) → (∀ i ≤ J, (H + (J - i : ℕ)) / K ≤ b i) →
      (∀ i ≤ J, b i ≤ K * (H + (J - i : ℕ))) → (∀ i < J, b i ≤ 2 * b (i + 1)) →
      ∀ j ≤ J, ∀ ρ r : ℕ → ℝ, (∀ i < j, ρ i ≤ Cr * (b i / b j) ^ A) →
      (∀ i < j, 0 ≤ r i) →
      (∀ i < j, r i ≤ Cs * (spinNoise (b (i + 1)) / (L : ℝ) ^ (j - (i + 1)) +
        spinNoise (b (i + 1)) ^ 2)) →
      (∀ i < j, 2 * longLag (b (i + 1)) ≤ j - (i + 1) → r i ≤ Cl * b (i + 1) ^ (-(A + 3))) →
      ∑ i ∈ Finset.range j, ρ i * r i ≤ C * spinNoise (b j) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  set Θ : ℝ := K ^ 2 * (512 * K + 516) with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  set KA : ℝ := Cr * Cl * 2 ^ A * K ^ 4 with hKA
  set K1 : ℝ := Cr * (2 * Θ) ^ A * Cs * K with hK1
  set K2 : ℝ := Cr * (2 * Θ) ^ A * Cs * K ^ 2 with hK2
  set W : ℝ := 32 * Real.sqrt (2 + Θ) + 2 with hW
  set Z : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun m => Real.rpow_nonneg (by positivity) _
  have hKA0 : 0 ≤ KA := by positivity
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  have hW0 : 0 ≤ W := by positivity
  refine ⟨KA * Z + K1 * 2 + K2 * W + 1, by positivity, ?_⟩
  intro L hL H hH J b hb1 hlow hup hstep j hj ρ r hρ hr0 hshort hlong
  have hbj1 : 1 ≤ b j := hb1 j hj
  have hbj : 0 < b j := one_pos.trans_le hbj1
  set g : ℝ := spinNoise (b j) with hg
  have hg0 : 0 ≤ g := spinNoise_nonneg _
  set N : ℕ := 2 * longLag (Θ * b j) with hN
  set y : ℝ := H + (J - j : ℕ) with hy
  have hy2 : 2 ≤ y := le_add_of_le_of_nonneg hH (Nat.cast_nonneg _)
  have hylow : y ≤ K * b j := by
    have h := hlow j hj
    rwa [div_le_iff₀ hK0, mul_comm] at h
  have hyup : b j ≤ K * y := hup j hj
  set F : ℕ → ℝ := fun m => KA * g * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) + K1 * g * (1 / 2) ^ m +
    (if m < N then K2 * g ^ 2 else 0) with hF
  have hterm : ∀ i ∈ Finset.range j, ρ i * r i ≤ F (j - (i + 1)) := by
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    set m : ℕ := j - (i + 1) with hm
    have hiJ : i < J := hij.trans_le hj
    have hsuccJ : i + 1 ≤ J := Nat.succ_le_of_lt hiJ
    have hdepth : H + ((J - (i + 1) : ℕ) : ℝ) = y + m := by
      have e : J - (i + 1) = (J - j) + m := by omega
      rw [e, hy, Nat.cast_add, add_assoc]
    have hb' : 1 ≤ b (i + 1) := hb1 _ hsuccJ
    have hb'0 : 0 < b (i + 1) := one_pos.trans_le hb'
    have hbi0 : 0 ≤ b i := zero_le_one.trans (hb1 i hiJ.le)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hb'up : b (i + 1) ≤ K * (y + m) := by
      rw [← hdepth]
      exact hup _ hsuccJ
    have hb'low : (y + m) / K ≤ b (i + 1) := by
      rw [← hdepth]
      exact hlow _ hsuccJ
    have hA1 : 0 ≤ KA * g * ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg hKA0 hg0) (Real.rpow_nonneg (by positivity) _)
    have hA2 : 0 ≤ K1 * g * (1 / 2) ^ m := mul_nonneg (mul_nonneg hK10 hg0) (by positivity)
    have hA3 : 0 ≤ (if m < N then K2 * g ^ 2 else 0) := by
      split_ifs
      · exact mul_nonneg hK20 (sq_nonneg _)
      · exact le_rfl
    change _ ≤ _ + _ + (if m < N then K2 * g ^ 2 else 0)
    by_cases hcase : 2 * longLag (b (i + 1)) ≤ m
    · have h := long_term_le hA hCr hCl hK hy2 hm0 hbj1 hyup hb' hb'low hbi0 (hstep i hiJ)
        (hr0 i hij) (hρ i hij) (hlong i hij hcase)
      rw [← hg, ← hKA] at h
      linarith
    · have hlag : (m : ℝ) ≤ 32 * Real.sqrt (2 + b (i + 1)) + 2 := by
        have h1 : (m : ℝ) ≤ 2 * (longLag (b (i + 1)) : ℝ) := by
          exact_mod_cast (not_le.mp hcase).le
        linarith [longLag_le hb'0.le]
      have hmy := short_lag_le hK hy2 hm0 hb'up hlag
      have hb'Θ : b (i + 1) ≤ Θ * b j := by
        have h1 : y + m ≤ (512 * K + 516) * y := by linarith
        refine hb'up.trans ((mul_le_mul_of_nonneg_left h1 hK0.le).trans ?_)
        have h2 : K * ((512 * K + 516) * y) ≤ K * ((512 * K + 516) * (K * b j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hylow (by positivity)) hK0.le
        refine h2.trans (le_of_eq ?_)
        rw [hΘ]
        ring
      have hb'j : b j ≤ K ^ 2 * b (i + 1) := by
        have h1 : y ≤ K * b (i + 1) := by
          rw [div_le_iff₀ hK0, mul_comm] at hb'low
          linarith
        refine hyup.trans ((mul_le_mul_of_nonneg_left h1 hK0.le).trans (le_of_eq ?_))
        ring
      have hmN : m < N := by
        have h1 := longLag_mono hb'0.le hb'Θ
        omega
      have h := short_term_le hA hCr hCs hK0.le hL hbj hb'0 hb'j hb'Θ hbi0 (hstep i hiJ)
        (hr0 i hij) (hρ i hij) (hshort i hij)
      rw [← hg, ← hK1, ← hK2] at h
      rw [ite_eq_left hmN]
      linarith
  have hreflect : ∑ i ∈ Finset.range j, F (j - (i + 1)) = ∑ m ∈ Finset.range j, F m := by
    rw [← Finset.sum_range_reflect F j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.sub_sub, Nat.add_comm]
  have hcount : (N : ℝ) * (K2 * g ^ 2) ≤ K2 * W * g := by
    have h := mul_le_mul_of_nonneg_left (two_longLag_mul_noise_le hΘ0 hbj1)
      (mul_nonneg hK20 hg0)
    rw [← hN, ← hg, ← hW] at h
    calc (N : ℝ) * (K2 * g ^ 2) = K2 * g * ((N : ℝ) * g) := by ring
      _ ≤ K2 * g * W := h
      _ = K2 * W * g := by ring
  refine (Finset.sum_le_sum hterm).trans (hreflect.le.trans ?_)
  refine (sum_lags_le hKA0 hK10 hK20 hg0 j N).trans ?_
  rw [← hZ]
  linarith

/-- A weighted power against an exponential. -/
theorem rpow_mul_exp_neg_le {a κ x : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hx : 0 ≤ x) :
    x ^ a * Real.exp (-(κ * x)) ≤ (a / κ) ^ a := by
  have h1 : κ * x / a ≤ Real.exp (κ * x / a) := by linarith [Real.add_one_le_exp (κ * x / a)]
  have h2 : x ^ a ≤ (a / κ) ^ a * Real.exp (κ * x) := by
    have hx' : x = a / κ * (κ * x / a) := by field_simp
    have h3 : (κ * x / a) ^ a ≤ Real.exp (κ * x) := by
      refine (Real.rpow_le_rpow (by positivity) h1 ha.le).trans (le_of_eq ?_)
      rw [← Real.exp_mul]
      congr 1
      field_simp
    calc x ^ a = (a / κ) ^ a * (κ * x / a) ^ a := by
          rw [← Real.mul_rpow (by positivity) (by positivity), ← hx']
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h2

/-- The first undoing of the cutoff, weighted by the quotient of the products, is of the order of
the noise, P2:L5078–5080. -/
theorem initial_le {A Cr Ce κ K : ℝ} (hA : 0 < A) (hCr : 0 ≤ Cr) (hCe : 0 ≤ Ce) (hκ : 0 < κ)
    (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ β bj ρ e : ℝ, 1 ≤ β → 1 ≤ bj → bj ≤ K ^ 2 * β → 0 ≤ e →
      ρ ≤ Cr * (β / bj) ^ A → e ≤ Ce * Real.exp (-(κ * β)) → ρ * e ≤ C * spinNoise bj := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have ha : 0 < A + 1 / 2 := by linarith
  set M : ℝ := ((A + 1 / 2) / κ) ^ (A + 1 / 2) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  refine ⟨Cr * Ce * M * K + 1, by positivity, fun β bj ρ e hβ hbj hbjβ he0 hρ he => ?_⟩
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hbj0 : 0 < bj := one_pos.trans_le hbj
  have hg0 := spinNoise_nonneg bj
  have h1 : ρ ≤ Cr * β ^ A := hρ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hβ0.le hbj0.le) (div_le_self hβ0.le hbj) hA.le) hCr)
  have h2 : β ^ A * Real.exp (-(κ * β)) ≤ M * (K * spinNoise bj) := by
    have h3 : β ^ A = β ^ (A + 1 / 2) * spinNoise β := by
      unfold spinNoise
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hβ0.le, ← Real.rpow_add hβ0]
      ring_nf
    rw [h3, mul_right_comm]
    exact mul_le_mul (rpow_mul_exp_neg_le ha hκ hβ0.le) (spinNoise_le_mul hK0.le hbj0 hβ0 hbjβ)
      (spinNoise_nonneg _) hM0
  calc ρ * e ≤ (Cr * β ^ A) * (Ce * Real.exp (-(κ * β))) :=
        mul_le_mul h1 he he0 (mul_nonneg hCr (Real.rpow_nonneg hβ0.le _))
    _ = Cr * Ce * (β ^ A * Real.exp (-(κ * β))) := by ring
    _ ≤ Cr * Ce * (M * (K * spinNoise bj)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hCr hCe)
    _ = Cr * Ce * M * K * spinNoise bj := by ring
    _ ≤ (Cr * Ce * M * K + 1) * spinNoise bj :=
        mul_le_mul_of_nonneg_right (by linarith) hg0

end SigmaModel.CalScalarRelative
