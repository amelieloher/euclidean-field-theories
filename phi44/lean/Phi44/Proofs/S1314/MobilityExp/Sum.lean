module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Phi44.Proofs.S1314.MobilityExp.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Summing the bands (paper lines 4916–4924)

`η_∞^{-1} − α_R(0)` is the increase of `α` beyond `R`. On the band `n` its increase is `2 log b (I₀ ± η) g_n²` at late
levels (`n ≥ 2k`) and at most `2C² log b g_n²` at every level. With `∑_{i≥m} g_i² = g_m/β_* + O(g_m²)` (Proposition 9.5)
and `g_{m+i} ≤ ρ g_m`, the sum is `2I₀ log b g_m/β_* + O(η g_m) + O_k(g_m²)`. We start the late bands at
`n₀ = m + 2k + 1`; the `2k + 1` earlier bands contribute `O(k g_m²)` (the paper's cases `m ≥ 2k` and `m < 2k`, line 4920,
handled at once).
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.MobilityExpAux

/-- **The expansion from the bands.** -/
public theorem expansion_sum {a : ℝ → ℝ} {L b I η β C₂ C₇ ρ R : ℝ} {gs : ℕ → ℝ} {m k : ℕ}
    (hb : 1 < b) (hmono : MonotoneOn a (Ioi 0)) (hlim : Tendsto a atTop (𝓝 L))
    (hd : ∀ r, 0 < r → DifferentiableAt ℝ a r)
    (hup : ∀ n : ℕ, ∀ r ∈ Icc (b ^ n) (b ^ (n + 1)), deriv a r ≤ 2 * C₂ ^ 2 * gs n ^ 2 / r)
    (hband : ∀ n : ℕ, 2 * k ≤ n → ∀ r ∈ Icc (b ^ n) (b ^ (n + 1)),
      2 * (I - η) * gs n ^ 2 / r ≤ deriv a r ∧ deriv a r ≤ 2 * (I + η) * gs n ^ 2 / r)
    (hsum : Summable fun i => gs i ^ 2)
    (htsum : |∑' i, gs (m + i) ^ 2 - gs m / β| ≤ C₇ * gs m ^ 2)
    (hcomp : ∀ i, gs (m + i) ≤ ρ * gs m) (hgpos : ∀ i, 0 < gs i)
    (hR : R ∈ Icc (b ^ m) (b ^ (m + 1))) (hη : 0 ≤ η) (hI : 0 ≤ I) (hC₇ : 0 ≤ C₇) :
    |L - a R - 2 * I * Real.log b / β * gs m| ≤
      2 * Real.log b * η / β * gs m +
        (2 * C₂ ^ 2 * Real.log b * (2 * k + 1) * ρ ^ 2 + 2 * Real.log b * η * C₇ +
          2 * I * Real.log b * (C₇ + (2 * k + 1) * ρ ^ 2)) * gs m ^ 2 := by
  have hb0 : 0 < b := by linarith
  have lb : 0 < Real.log b := Real.log_pos hb
  have hpow : ∀ n : ℕ, 0 < b ^ n := fun n => pow_pos hb0 n
  have hlog : ∀ n : ℕ, Real.log (b ^ (n + 1)) - Real.log (b ^ n) = Real.log b := by
    intro n
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hdI : ∀ n : ℕ, ∀ r ∈ Icc (b ^ n) (b ^ (n + 1)), DifferentiableAt ℝ a r :=
    fun n r hr => hd r (lt_of_lt_of_le (hpow n) hr.1)
  have hle : ∀ n : ℕ, b ^ n ≤ b ^ (n + 1) := fun n => pow_le_pow_right₀ hb.le (Nat.le_succ n)
  -- the bands
  have bandUp : ∀ n : ℕ, a (b ^ (n + 1)) - a (b ^ n) ≤ 2 * C₂ ^ 2 * gs n ^ 2 * Real.log b := by
    intro n
    have := band_log_upper (hpow n) (hle n) (hdI n) (hup n)
    rwa [hlog] at this
  have bandTwo : ∀ n : ℕ, 2 * k ≤ n →
      2 * (I - η) * gs n ^ 2 * Real.log b ≤ a (b ^ (n + 1)) - a (b ^ n) ∧
        a (b ^ (n + 1)) - a (b ^ n) ≤ 2 * (I + η) * gs n ^ 2 * Real.log b := by
    intro n hn
    have := band_log (hpow n) (hle n) (hdI n) (fun r hr => (hband n hn r hr).1) (fun r hr => (hband n hn r hr).2)
    rwa [hlog] at this
  set n₀ := m + (2 * k + 1) with hn₀
  set gm := gs m with hgm
  have hgm0 : 0 < gm := hgpos m
  -- the early bands
  set F := ∑ i ∈ Finset.range (2 * k + 1), gs (m + i) ^ 2 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hFle : F ≤ (2 * k + 1) * ρ ^ 2 * gm ^ 2 := by
    calc F ≤ ∑ _i ∈ Finset.range (2 * k + 1), ρ ^ 2 * gm ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (hgpos _).le (hcomp i) 2
      _ = (2 * k + 1) * ρ ^ 2 * gm ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hmonoN : ∀ p q : ℕ, p ≤ q → a (b ^ p) ≤ a (b ^ q) := fun p q hpq =>
    hmono (hpow p) (hpow q) (pow_le_pow_right₀ hb.le hpq)
  have hPiece : a (b ^ n₀) - a (b ^ m) ≤ 2 * C₂ ^ 2 * Real.log b * F := by
    have e : a (b ^ n₀) - a (b ^ m) = ∑ i ∈ Finset.range (2 * k + 1), (a (b ^ (m + i + 1)) - a (b ^ (m + i))) := by
      rw [show a (b ^ n₀) - a (b ^ m) = (fun i => a (b ^ (m + i))) (2 * k + 1) - (fun i => a (b ^ (m + i))) 0 by
        simp [hn₀]]
      exact (Finset.sum_range_sub (fun i => a (b ^ (m + i))) (2 * k + 1)).symm
    rw [e, hF, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by have := bandUp (m + i); linarith
  have hRpos : 0 < R := lt_of_lt_of_le (hpow m) hR.1
  have haR1 : a (b ^ m) ≤ a R := hmono (hpow m) hRpos hR.1
  have haR2 : a R ≤ a (b ^ n₀) := hmono hRpos (hpow n₀) (hR.2.trans (pow_le_pow_right₀ hb.le (by omega)))
  -- the late bands
  set u : ℕ → ℝ := fun i => a (b ^ (n₀ + i)) with hu
  have hu_mono : Monotone u := fun p q hpq => hmonoN _ _ (by omega)
  have hu_lim : Tendsto u atTop (𝓝 L) :=
    hlim.comp (tendsto_atTop_mono (fun i => pow_le_pow_right₀ hb.le (Nat.le_add_left i n₀))
      (tendsto_pow_atTop_atTop_of_one_lt hb))
  have hTail := hasSum_sub_of_monotone hu_mono hu_lim
  have hsumS : Summable fun i => gs (n₀ + i) ^ 2 :=
    (hsum.comp_injective (add_right_injective n₀) :)
  set S := ∑' i, gs (n₀ + i) ^ 2 with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun i => sq_nonneg _
  have hTailUp : L - u 0 ≤ 2 * (I + η) * Real.log b * S := by
    refine hasSum_le (fun i => ?_) hTail ((hsumS.hasSum).mul_left (2 * (I + η) * Real.log b))
    have := (bandTwo (n₀ + i) (by omega)).2
    simp only [hu]
    rw [show n₀ + (i + 1) = n₀ + i + 1 by ring]
    linarith
  have hTailLo : 2 * (I - η) * Real.log b * S ≤ L - u 0 := by
    refine hasSum_le (fun i => ?_) ((hsumS.hasSum).mul_left (2 * (I - η) * Real.log b)) hTail
    have := (bandTwo (n₀ + i) (by omega)).1
    simp only [hu]
    rw [show n₀ + (i + 1) = n₀ + i + 1 by ring]
    linarith
  have hu0 : u 0 = a (b ^ n₀) := by simp [hu]
  -- `∑_{i≥m} g_i² = F + S`
  have hsumm : Summable fun i => gs (m + i) ^ 2 := (hsum.comp_injective (add_right_injective m) :)
  have hsplit : ∑' i, gs (m + i) ^ 2 = F + S := by
    rw [← hsumm.sum_add_tsum_nat_add (2 * k + 1)]
    congr 1
    refine tsum_congr fun i => ?_
    rw [hn₀]
    congr 2
    ring
  rw [hsplit, abs_le] at htsum
  -- the final estimate
  have hSle : S ≤ gm / β + C₇ * gm ^ 2 := by linarith
  have k1 : Real.log b * η * S ≤ Real.log b * η * (gm / β + C₇ * gm ^ 2) :=
    mul_le_mul_of_nonneg_left hSle (by positivity)
  have k2 : Real.log b * F ≤ Real.log b * ((2 * k + 1) * ρ ^ 2 * gm ^ 2) :=
    mul_le_mul_of_nonneg_left hFle lb.le
  have k3 : I * Real.log b * F ≤ I * Real.log b * ((2 * k + 1) * ρ ^ 2 * gm ^ 2) :=
    mul_le_mul_of_nonneg_left hFle (by positivity)
  have k4 : C₂ ^ 2 * (Real.log b * F) ≤ C₂ ^ 2 * (Real.log b * ((2 * k + 1) * ρ ^ 2 * gm ^ 2)) :=
    mul_le_mul_of_nonneg_left k2 (sq_nonneg _)
  have k5 : I * Real.log b * (S - gm / β) ≤ I * Real.log b * (C₇ * gm ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k6 : I * Real.log b * (-(C₇ * gm ^ 2) - F) ≤ I * Real.log b * (S - gm / β) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hC7g : 0 ≤ C₇ * gm ^ 2 := by positivity
  have hkρ : 0 ≤ (2 * (k : ℝ) + 1) * ρ ^ 2 * gm ^ 2 := by positivity
  have e1 : 2 * I * Real.log b / β * gm = 2 * (I * Real.log b * (gm / β)) := by ring
  have e2 : 2 * Real.log b * η / β * gm = 2 * (Real.log b * η * (gm / β)) := by ring
  rw [hu0] at hTailUp hTailLo
  have k7 : 0 ≤ I * Real.log b * ((2 * k + 1) * ρ ^ 2 * gm ^ 2) := by positivity
  have k8 : 0 ≤ C₂ ^ 2 * (Real.log b * ((2 * k + 1) * ρ ^ 2 * gm ^ 2)) := by positivity
  have k9 : 0 ≤ Real.log b * η * S := by positivity
  have e3 : 2 * (I + η) * Real.log b * S = 2 * (I * Real.log b * S) + 2 * (Real.log b * η * S) := by ring
  have e4 : 2 * (I - η) * Real.log b * S = 2 * (I * Real.log b * S) - 2 * (Real.log b * η * S) := by ring
  have e5 : 2 * C₂ ^ 2 * Real.log b * F = 2 * (C₂ ^ 2 * (Real.log b * F)) := by ring
  have e6 : I * Real.log b * (S - gm / β) = I * Real.log b * S - I * Real.log b * (gm / β) := by ring
  have e7 : I * Real.log b * (-(C₇ * gm ^ 2) - F) = -(I * Real.log b * (C₇ * gm ^ 2)) - I * Real.log b * F := by
    ring
  have e8 : Real.log b * η * (gm / β + C₇ * gm ^ 2) =
      Real.log b * η * (gm / β) + Real.log b * η * C₇ * gm ^ 2 := by ring
  have e9 : (2 * C₂ ^ 2 * Real.log b * (2 * k + 1) * ρ ^ 2 + 2 * Real.log b * η * C₇ +
      2 * I * Real.log b * (C₇ + (2 * k + 1) * ρ ^ 2)) * gm ^ 2 =
      2 * (C₂ ^ 2 * (Real.log b * ((2 * k + 1) * ρ ^ 2 * gm ^ 2))) + 2 * (Real.log b * η * C₇ * gm ^ 2) +
        2 * (I * Real.log b * (C₇ * gm ^ 2)) + 2 * (I * Real.log b * ((2 * k + 1) * ρ ^ 2 * gm ^ 2)) := by ring
  rw [abs_le, e1, e2, e9]
  rw [e3] at hTailUp
  rw [e4] at hTailLo
  rw [e5] at hPiece
  rw [e6] at k5 k6
  rw [e7] at k6
  rw [e8] at k1
  constructor
  · linarith
  · linarith

end Phi44.Proofs.MobilityExpAux
