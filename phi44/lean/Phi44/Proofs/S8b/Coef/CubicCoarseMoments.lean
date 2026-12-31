module

public import Phi44.Proofs.S8b.Coef.CubicConsecutive
public import Phi44.Statements.S8a.StepKernels
import Phi44.Proofs.S7.Convex.Envelope
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive coarse moments of the cubic contraction

Exponential localization controls both the total and the second moment.
The coarse sum thus keeps the consecutive-level rate (paper lines
2136 and 2140).
-/

open Filter Finset Real
open scoped Topology

namespace Phi44.Proofs

private theorem coef_firstCoordSq_le_dist1 {N : ℕ} [NeZero N] (z : TorusSite N) :
    firstCoordSq z ≤ (torusDist1 0 z : ℝ) ^ 2 := by
  have hc : cdist 0 (z 0) = (z 0).valMinAbs.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min, cdist, sub_zero, zero_sub, min_comm, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h : cdist 0 (z 0) ≤ torusDist1 0 z :=
    single_le_sum (f := fun i : Fin 4 => cdist ((0 : TorusSite N) i) (z i))
      (fun _ _ => Nat.zero_le _) (mem_univ 0)
  rw [hc] at h
  have H : |((z 0).valMinAbs : ℝ)| ≤ (torusDist1 0 z : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast h
  unfold firstCoordSq
  rw [← sq_abs ((z 0).valMinAbs : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) H 2

private theorem coef_coarse_moment_bound {a : ℝ} (ha : 0 < a) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (F : TorusSite N → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ y, |F y| ≤ ε * exp (-a * torusDist1 0 y)) →
      |∑ y, F y| ≤ B * ε ∧ |∑ y, firstCoordSq y * F y| ≤ B * ε := by
  let S := (2 * (1 - exp (-(a / 2)))⁻¹) ^ 4
  have hS : 0 < S := by
    have hh := exp_lt_one_iff.mpr (show -(a / 2) < 0 by linarith)
    dsimp [S]
    positivity
  let B := 1 + 2 / (a / 2) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B * S, by positivity, ?_⟩
  intro N _ F ε hε hF
  have hsum : ∑ y : TorusSite N, exp (-(a / 2) * torusDist1 0 y) ≤ S :=
    levels_sum_exp_dist1 _ (half_pos ha) 0
  have hW (y : TorusSite N) : 1 + firstCoordSq y ≤ B * exp (a / 2 * torusDist1 0 y) := by
    let d := (torusDist1 0 y : ℝ)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hh := pow_div_factorial_le_exp (a / 2 * d) (by positivity) 2
    have hpow : d ^ 2 ≤ 2 / (a / 2) ^ 2 * exp (a / 2 * d) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (half_pos ha) _), mul_comm _ ((a / 2) ^ 2), ← mul_pow]
      have h₂ : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      rw [h₂] at hh
      simpa only [mul_comm (2 : ℝ)] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hh
    have hone : 1 ≤ exp (a / 2 * d) := one_le_exp_iff.mpr (by positivity)
    refine (add_le_add hone ((coef_firstCoordSq_le_dist1 y).trans hpow)).trans_eq ?_
    dsimp only [B, d]
    rw [add_mul, one_mul]
  have hAbs : ∑ y : TorusSite N, (1 + firstCoordSq y) * |F y| ≤ B * S * ε := by
    have hpoint (y : TorusSite N) :
        (1 + firstCoordSq y) * |F y| ≤ B * ε * exp (-(a / 2) * torusDist1 0 y) := by
      refine (mul_le_mul (hW y) (hF y) (abs_nonneg _) (by positivity)).trans_eq ?_
      calc
        _ = B * ε * (exp (a / 2 * torusDist1 0 y) * exp (-a * torusDist1 0 y)) := by ring
        _ = _ := by rw [← exp_add]; congr 2; ring
    refine (sum_le_sum fun y _ => hpoint y).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum (mul_nonneg hB.le hε)).trans_eq (by ring)
  refine ⟨(abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => ?_).trans hAbs),
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => ?_).trans hAbs)⟩
  · exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

/-- Uniform bounds for the cubic total and second moment, and a
consecutive-level comparison for both on the same coarse torus. -/
public theorem coef_stepS_consecutive_moments
    (href : GaussianReference.Stmt) (hlevels : ConsecutiveLevels.Stmt)
    (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt) (hk : StepKernels.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 64 ≤ b → Odd b →
      ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (N : ℕ) [NeZero N], Even N →
        ∀ (m : ℕ), 1 ≤ m → ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ →
        1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
        let S := stepS b m N ν t
        let S' := stepS b (m - 1) N ν t
        |matrixTotal S'| ≤ K ∧ |secondMoment S'| ≤ K ∧
        |matrixTotal S - matrixTotal S'| ≤ K * ((b : ℝ) ^ m) ^ (-c) ∧
        |secondMoment S - secondMoment S'| ≤ K * ((b : ℝ) ^ m) ^ (-c) := by
  obtain ⟨r, hr₀, hS⟩ := coef_stepS_consecutive href hlevels hr hc
  filter_upwards [hk, Ioc_mem_nhdsGT hr₀] with ρ hK hρ
  intro b _ hb ho
  have hb' : 3 ≤ b := by omega
  obtain ⟨c, hc₀, a, ha, C, hC, hS⟩ := hS ρ hρ b hb ho
  obtain ⟨_, _, B, hB, hK⟩ := hK b hb' ho
  obtain ⟨U, hU, hsum⟩ := coef_coarse_moment_bound ha
  obtain ⟨V, hV, hsum'⟩ := coef_coarse_moment_bound (half_pos hρ.1)
  have hEnv : 0 < convexExpMass ρ := convexExpMass_pos hρ.1
  let K := U * C + V * (B * convexExpMass ρ)
  have hK₀ : 0 < K := by dsimp [K]; positivity
  refine ⟨c, hc₀, K, hK₀, ?_⟩
  intro N _ hN m hm t ht hsize ν hν S S'
  let ε := C * ((b : ℝ) ^ m) ^ (-c)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hA (y : TorusSite N) : |S' 0 y| ≤ B * convexExpMass ρ * exp (-(ρ / 2) * torusDist1 0 y) := by
    have H := (hK N hN (m - 1) ν hν t ht hsize).2.2.2.2.2.2 0 y
    refine H.trans ((mul_le_mul_of_nonneg_left (convex_env_pair (2 * ρ) (mul_pos (by norm_num) hρ.1) 0 y) hB.le).trans ?_)
    rw [← mul_assoc, show 2 * ρ / 2 = ρ by ring]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (levels_dist1_le_two_dist (0 : TorusSite N) y) hρ.1.le]
  obtain ⟨h₀, h₁⟩ := hsum' N (S' 0) (mul_nonneg hB.le hEnv.le) hA
  obtain ⟨h₂, h₃⟩ := hsum N (fun y => S 0 y - S' 0 y) hε (hS N hN m hm t ht hsize ν hν 0)
  have hK₁ : V * (B * convexExpMass ρ) ≤ K := le_add_of_nonneg_left (by positivity)
  have hK₂ : U * ε ≤ K * ((b : ℝ) ^ m) ^ (-c) := by
    calc
      _ = (U * C) * ((b : ℝ) ^ m) ^ (-c) := by dsimp only [ε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨h₀.trans hK₁, h₁.trans hK₁, ?_, ?_⟩
  · simpa only [matrixTotal, sum_sub_distrib] using h₂.trans hK₂
  · simpa only [secondMoment, mul_sub, sum_sub_distrib] using h₃.trans hK₂

end Phi44.Proofs
