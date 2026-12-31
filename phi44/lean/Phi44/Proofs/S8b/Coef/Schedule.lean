module

public import Phi44.Statements.Foundations.S8a.CoefficientDomains
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scheduled bounds for Proposition 8.12

The coefficient denominators use the mass at level `m + 1`. The long-line
comparison uses the mass at level `m` and the error in paper line 2164.
-/

open Filter Topology

namespace Phi44.Proofs

/-- The three denominators at the literal mass argument of the coefficients. -/
public theorem coef_denominators_at_step (h : ReferenceTotals.partRef.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
    ∀ ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4),
      let N' := levelSide Q b M (m + 1)
      let t' := (b : ℝ) ^ 2 * s.sched m
      0 < tensorTotal (quarticProfile b (m + 1) N' ν t') ∧
      0 < matrixTotal (refInvDerivT b (m + 1) N' ν t') ∧
      0 < -secondMoment (refInvDerivNu b (m + 1) N' ν t') := by
  filter_upwards [StepCoefficientDomains.of_partRef h b hb hodd] with θ hθ
  intro Q _ hQ M s m hm ν hν N' t'
  have hν' : ν ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hν.1], by linarith [hν.2]⟩
  rw [show t' = s.sched (m + 1) from (s.sched_succ (NeZero.ne b) m).symm]
  exact hθ Q hQ M s m hm ν hν'

/-- The error in the long-line comparison, at a scheduled mass no larger than `θ`. -/
public theorem coef_longline_schedule {b Q M : ℕ} {θ : ℝ} (s : Stop b θ M)
    (hQ : IsDepthRatio b θ Q) (hθ : θ ≤ 1) {m : ℕ} (hm : m ≤ s.n) :
    let N := (levelSide Q b M m : ℝ)
    let t := s.sched m
    1 / N + t * Real.log (2 / t) + 1 / (t * N ^ 4) ≤
      5 * ((b : ℝ) ^ m / (b : ℝ) ^ s.n) := by
  intro N t
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b from by have := s.three_le_b; omega)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from by have := s.three_le_b; omega)
  let r := (b : ℝ) ^ m / (b : ℝ) ^ s.n
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).2 (pow_le_pow_right₀ hb1 hm)
  have ht : 0 < t := s.sched_pos m
  have ht_eq : t = s.θ' * r ^ 2 := by
    dsimp [t, r, Stop.sched]
    congr 1
    rw [← zpow_natCast (b : ℝ) m, ← zpow_natCast (b : ℝ) s.n,
      ← zpow_sub₀ hb.ne', ← zpow_natCast _ 2, ← zpow_mul]
    congr 1
    ring
  have ht_r : t ≤ r ^ 2 := by
    rw [ht_eq]
    exact mul_le_of_le_one_left (sq_nonneg r) (s.upper.trans hθ)
  have hNr : 1 ≤ N * r := by
    have hsplit : M - m = (M - s.n) + (s.n - m) := by have := s.n_le; omega
    have hsplit' : s.n = (s.n - m) + m := by omega
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ.2.1
    change 1 ≤ (↑(levelSide Q b M m) : ℝ) * ((b : ℝ) ^ m / (b : ℝ) ^ s.n)
    simp only [levelSide, Nat.cast_mul, Nat.cast_pow]
    rw [hsplit, pow_add]
    conv_rhs =>
      rw [hsplit', pow_add]
    calc
      1 ≤ (Q : ℝ) * (b : ℝ) ^ (M - s.n) :=
        one_le_mul_of_one_le_of_one_le hQ1 (one_le_pow₀ hb1)
      _ = _ := by
        field_simp
        simp only [hsplit'.symm]
  have hN0 : 0 < N := by
    dsimp [N, levelSide]
    exact_mod_cast Nat.mul_pos hQ.2.1 (pow_pos (Nat.cast_pos.mp hb) _)
  have hNinv : 1 / N ≤ r := (div_le_iff₀ hN0).2 (by simpa only [mul_comm] using hNr)
  have hIR : 1 ≤ t * N ^ 2 := s.one_le_sched_mul_sq hQ (hm.trans s.n_le)
  have hwrap : 1 / (t * N ^ 4) ≤ r := by
    calc
      1 / (t * N ^ 4) = (1 / N) ^ 2 / (t * N ^ 2) := by field_simp
      _ ≤ (1 / N) ^ 2 := div_le_self (sq_nonneg _) hIR
      _ ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hNinv _
      _ ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hsqrt : √t ≤ r := (Real.sqrt_le_iff).2 ⟨hr.le, ht_r⟩
  have hlog : Real.log (2 / t) ≤ 3 / √t := by
    have h : Real.log (√(2 / t)) ≤ √(2 / t) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity))
    rw [Real.log_sqrt (by positivity), Real.sqrt_div (by norm_num)] at h
    have h2 : (2 : ℝ) * √2 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      Real.log (2 / t) ≤ 2 * (√2 / √t - 1) := by linarith
      _ ≤ 3 / √t := by
        rw [mul_sub, ← mul_div_assoc]
        linarith [div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg t)]
  have hmass : t * Real.log (2 / t) ≤ 3 * r := by
    calc
      t * Real.log (2 / t) ≤ t * (3 / √t) := mul_le_mul_of_nonneg_left hlog ht.le
      _ = 3 * √t := by
        rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos.2 ht).ne']
        nlinarith [Real.sq_sqrt ht.le]
      _ ≤ 3 * r := by linarith
  linarith

end Phi44.Proofs
