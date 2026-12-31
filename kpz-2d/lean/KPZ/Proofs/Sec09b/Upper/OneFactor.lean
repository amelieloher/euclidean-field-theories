module

public import KPZ.Statements.Sec09b.Drop
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Proposition 9.25: one factor of two over `√N₀`

The claim (9.23),
`A(N₀ s) ≤ ½ √N₀ A(s)` for `s ≥ s₀`, `N₀ = J^k`. The energies at the scales `J^i s` of one
partition of `[0, N₀ s]` obey the recursion of Lemma 9.24,
`ℰ(J^{i+1} s) ≤ 7/8 ℰ(J^i s) + ε C² N₀ A(s)² / 8`, and the last energy bounds the variance.
-/

open MeasureTheory ProbabilityTheory

namespace KPZ.Upper

/-- Solution of the recursion `E_{i+1} ≤ 7/8 E_i + b/8`. -/
private theorem rec_bound (E : ℕ → ℝ) (a b : ℝ) (k : ℕ) (h0 : E 0 ≤ a)
    (hstep : ∀ i < k, E (i + 1) ≤ 7 / 8 * E i + b / 8) :
    ∀ i ≤ k, E i ≤ (7 / 8) ^ i * a + (1 - (7 / 8) ^ i) * b := by
  intro i
  induction i with
  | zero => intro _; simpa using h0
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hstep i (by omega)
    rw [pow_succ]
    linarith only [h1, h2]

/-- **Claim (9.23)** (the proof of Proposition 9.25), for one parameter and one noise: given the
bounds of Lemma 9.21 and Lemma 9.24, `A(J^k s) ≤ ½ √(J^k) A(s)` for `s ≥ s₀`. -/
public theorem one_factor {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (η : Mollifier) (d v C ε s₀ : ℝ) (J k : ℕ) (hJ : 2 ≤ J)
    (hk : 4 ≤ k) (hC1 : 1 ≤ C) (hε : ε * (32 * C ^ 2) = 1) (hCk : C * (7 / 8) ^ k ≤ 1 / 32)
    (hs₀ : 4 ≤ s₀)
    (hE : ∀ s : ℝ, 4 ≤ s → ∀ n : ℕ, 1 ≤ n →
      partitionEnergy P ξ (twoEndedHeight η d v ξ 0 (n * s) 0 0) s n ≤
        C * n * twoEndedGrowthSize η d v P ξ s ^ 2)
    (hV : ∀ t : ℝ, 4 ≤ t →
      variance (twoEndedHeight η d v ξ 0 t 0 0) P ≤
        partitionEnergy P ξ (twoEndedHeight η d v ξ 0 t 0 0) t 1)
    (hsq : ∀ S T : ℝ, 2 ≤ S → S ≤ T →
      twoEndedGrowthSize η d v P ξ T ≤ C * (T / S) ^ (1 / 2 : ℝ) * twoEndedGrowthSize η d v P ξ S)
    (hdrop : ∀ s : ℝ, s₀ ≤ s → ∀ n : ℕ, J ∣ n →
      partitionEnergy P ξ (twoEndedHeight η d v ξ 0 (n * s) 0 0) s n ≤
        8 * (partitionEnergy P ξ (twoEndedHeight η d v ξ 0 (n * s) 0 0) s n -
          partitionEnergy P ξ (twoEndedHeight η d v ξ 0 (n * s) 0 0) (J * s) (n / J)) +
          ε * n * twoEndedGrowthSize η d v P ξ s ^ 2)
    (s : ℝ) (hs : s₀ ≤ s) :
    twoEndedGrowthSize η d v P ξ (((J ^ k : ℕ) : ℝ) * s) ≤
      1 / 2 * Real.sqrt ((J ^ k : ℕ) : ℝ) * twoEndedGrowthSize η d v P ξ s := by
  set A : ℝ → ℝ := twoEndedGrowthSize η d v P ξ with hA
  have hA1 : ∀ r, 1 ≤ A r := fun r => by
    simp only [hA, twoEndedGrowthSize]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  set N : ℕ := J ^ k with hN
  have hN16 : 16 ≤ N := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      _ ≤ J ^ k := Nat.pow_le_pow_left hJ k
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hs4 : 4 ≤ s := le_trans hs₀ hs
  have hspos : 0 < s := by linarith only [hs4]
  set F : Ω → ℝ := twoEndedHeight η d v ξ 0 ((N : ℝ) * s) 0 0 with hF
  set B : ℝ := A s ^ 2 with hB
  -- the energies at the scales `J^i s`
  set En : ℕ → ℝ := fun i => partitionEnergy P ξ F ((J : ℝ) ^ i * s) (J ^ (k - i)) with hEn
  have hE0 : En 0 ≤ C * N * B := by
    have := hE s hs4 N (by omega)
    simpa [hEn, hF, hN, hB] using this
  have hstep : ∀ i < k, En (i + 1) ≤ 7 / 8 * En i + (ε * C ^ 2 * N * B) / 8 := by
    intro i hi
    have hdv : J ∣ J ^ (k - i) := dvd_pow_self J (by omega)
    have hscale : ((J ^ (k - i) : ℕ) : ℝ) * ((J : ℝ) ^ i * s) = (N : ℝ) * s := by
      rw [hN]; push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le]
    have hJi : (1 : ℝ) ≤ (J : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ J))
    have hsi : s ≤ (J : ℝ) ^ i * s := le_mul_of_one_le_left hspos.le hJi
    have hd := hdrop ((J : ℝ) ^ i * s) (hs.trans hsi) (J ^ (k - i)) hdv
    rw [hscale] at hd
    have hJ1 : J ^ (k - i) / J = J ^ (k - (i + 1)) := by
      have : k - i = (k - (i + 1)) + 1 := by omega
      rw [this, pow_succ, Nat.mul_div_cancel _ (by omega)]
    have hsc2 : (J : ℝ) * ((J : ℝ) ^ i * s) = (J : ℝ) ^ (i + 1) * s := by ring
    rw [hsc2, hJ1] at hd
    -- the size at scale `J^i s`
    have hAi : A ((J : ℝ) ^ i * s) ^ 2 ≤ C ^ 2 * (J : ℝ) ^ i * B := by
      have h1 := hsq s ((J : ℝ) ^ i * s) (by linarith only [hs4]) hsi
      have h2 : ((J : ℝ) ^ i * s / s) = (J : ℝ) ^ i := by field_simp
      rw [h2] at h1
      have h4 : (((J : ℝ) ^ i) ^ (1 / 2 : ℝ)) ^ 2 = (J : ℝ) ^ i := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h0 : 0 ≤ A ((J : ℝ) ^ i * s) := zero_le_one.trans (hA1 _)
      calc A ((J : ℝ) ^ i * s) ^ 2 ≤ (C * ((J : ℝ) ^ i) ^ (1 / 2 : ℝ) * A s) ^ 2 :=
            pow_le_pow_left₀ h0 h1 2
        _ = C ^ 2 * (((J : ℝ) ^ i) ^ (1 / 2 : ℝ)) ^ 2 * B := by rw [hB]; ring
        _ = C ^ 2 * (J : ℝ) ^ i * B := by rw [h4]
    have hn : ((J ^ (k - i) : ℕ) : ℝ) * (J : ℝ) ^ i = N := by
      rw [hN]; push_cast; rw [← pow_add, Nat.sub_add_cancel hi.le]
    have hεpos : 0 ≤ ε := by
      have hp : 0 < ε * (32 * C ^ 2) := by rw [hε]; exact zero_lt_one
      have hC0 : 0 ≤ C := zero_le_one.trans hC1
      exact (pos_of_mul_pos_left hp (mul_nonneg (by norm_num) (pow_nonneg hC0 2))).le
    have hbound : ε * ((J ^ (k - i) : ℕ) : ℝ) * A ((J : ℝ) ^ i * s) ^ 2 ≤
        ε * C ^ 2 * N * B := by
      calc ε * ((J ^ (k - i) : ℕ) : ℝ) * A ((J : ℝ) ^ i * s) ^ 2
          ≤ ε * ((J ^ (k - i) : ℕ) : ℝ) * (C ^ 2 * (J : ℝ) ^ i * B) := by
            gcongr
        _ = ε * C ^ 2 * (((J ^ (k - i) : ℕ) : ℝ) * (J : ℝ) ^ i) * B := by ring
        _ = ε * C ^ 2 * N * B := by rw [hn]
    have hEi : En i = partitionEnergy P ξ F ((J : ℝ) ^ i * s) (J ^ (k - i)) := rfl
    have hEi1 : En (i + 1) =
        partitionEnergy P ξ F ((J : ℝ) ^ (i + 1) * s) (J ^ (k - (i + 1))) := rfl
    rw [hEi1]
    rw [hEi]
    linarith only [hd, hbound]
  have hrec := rec_bound En (C * N * B) (ε * C ^ 2 * N * B) k hE0 hstep k le_rfl
  have hEk : En k ≤ (7 / 8) ^ k * (C * N * B) +
      (1 - (7 / 8) ^ k) * (ε * C ^ 2 * N * B) := hrec
  have hεC : ε * C ^ 2 = 1 / 32 := by linarith only [hε]
  -- the last energy is a bound for the variance
  have hvar : variance F P ≤ En k := by
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hNr]
    have := hV ((N : ℝ) * s) (hs4.trans (le_mul_of_one_le_left hspos.le hN1))
    simpa [hEn, hF, hN] using this
  have hB0 : 0 ≤ B := by positivity
  have hNB : 0 ≤ (N : ℝ) * B := by positivity
  have hx0 : 0 ≤ (7 / 8 : ℝ) ^ k := by positivity
  have hvar2 : variance F P ≤ (1 / 16) * ((N : ℝ) * B) := by
    have e1 : (7 / 8 : ℝ) ^ k * (C * N * B) = (C * (7 / 8) ^ k) * ((N : ℝ) * B) := by ring
    have e2 : (1 - (7 / 8 : ℝ) ^ k) * (ε * C ^ 2 * N * B) =
        (1 - (7 / 8 : ℝ) ^ k) * (1 / 32) * ((N : ℝ) * B) := by rw [hεC]; ring
    have h3 : (C * (7 / 8) ^ k) * ((N : ℝ) * B) ≤ (1 / 32) * ((N : ℝ) * B) :=
      mul_le_mul_of_nonneg_right hCk hNB
    have h4 : (1 - (7 / 8 : ℝ) ^ k) * (1 / 32) * ((N : ℝ) * B) ≤
        (1 / 32) * ((N : ℝ) * B) := by
      have : (1 - (7 / 8 : ℝ) ^ k) * (1 / 32) ≤ 1 / 32 := by linarith only [hx0]
      exact mul_le_mul_of_nonneg_right this hNB
    linarith only [hvar, hEk, e1, e2, h3, h4]
  -- take square roots
  have hsd : Real.sqrt (variance F P) ≤ 1 / 4 * Real.sqrt N * A s := by
    calc Real.sqrt (variance F P) ≤ Real.sqrt ((1 / 16) * ((N : ℝ) * B)) :=
          Real.sqrt_le_sqrt hvar2
      _ = 1 / 4 * Real.sqrt N * A s := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity), hB,
          Real.sqrt_sq (zero_le_one.trans (hA1 s))]
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        ring
  have hsN : (4 : ℝ) ≤ Real.sqrt N := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; exact hN16)
  have hAs : Real.sqrt N ≤ Real.sqrt N * A s :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) (hA1 s)
  show A ((N : ℝ) * s) ≤ 1 / 2 * Real.sqrt N * A s
  have : A ((N : ℝ) * s) = 1 + Real.sqrt (variance F P) := rfl
  rw [this]
  linarith only [hsN, hAs, hsd]

end KPZ.Upper
