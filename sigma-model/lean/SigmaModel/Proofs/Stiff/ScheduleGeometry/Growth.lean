module

public import SigmaModel.Defs.Scales
import SigmaModel.Proofs.Point.Susceptibility.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The weak-scale length times a geometric factor beats every polynomial, uniformly in the
number of factors. It is used for `ScheduleGeometry.Stmt`, P2:L2976–2980. The argument is that of
`SigmaModel/Proofs/Stiff/BufferGeometry/Geometry.lean`, where it is private. -/

public section

open Filter

namespace SigmaModel.ScheduleGeometry

/-- For `H` large, `K (H+k)^q + 1 ≤ a r_H L^k` for all `k`. -/
theorem exists_pow_le_rBeta_mul_pow {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (K : ℝ) (q : ℕ) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ k : ℕ,
      K * (H + k) ^ q + 1 ≤ a * rBeta n H * (L : ℝ) ^ k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hL₀ : (0 : ℝ) < L := by linarith
  let K' := max K 1
  let δ := min (1 / ((n : ℝ) - 2)) (Real.log L)
  have hδ : 0 < δ := lt_min (one_div_pos.mpr (by linarith)) (Real.log_pos hL')
  have hev := (tendsto_exp_mul_div_rpow_atTop (q : ℝ) δ hδ).eventually_ge_atTop (2 * K' / a)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨max 1 T, le_max_left _ _, fun H hH k => ?_⟩
  have hH₁ : 1 ≤ H := (le_max_left _ _).trans hH
  have ht₁ : 1 ≤ H + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have htq : 1 ≤ (H + (k : ℝ)) ^ q := one_le_pow₀ ht₁
  have hlarge := hT (H + (k : ℝ)) (by linarith [le_max_right 1 T, Nat.cast_nonneg (α := ℝ) k])
  rw [Real.rpow_natCast] at hlarge
  have hlarge' := (le_div_iff₀ (by positivity : 0 < (H + (k : ℝ)) ^ q)).mp hlarge
  rw [div_mul_eq_mul_div] at hlarge'
  have hlarge'' := (div_le_iff₀ ha).mp hlarge'
  have hrateH : δ * H ≤ logLength n H := calc
    _ ≤ (1 / ((n : ℝ) - 2)) * H :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
    _ = H / ((n : ℝ) - 2) := by ring
    _ ≤ _ := PointSusceptibilityTools.logLength_lower hn hH₁
  have hratek : δ * (k : ℝ) ≤ k * Real.log L := by
    rw [mul_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg k)
  calc
    _ ≤ 2 * K' * (H + (k : ℝ)) ^ q := by
      have h1 : K * (H + (k : ℝ)) ^ q ≤ K' * (H + (k : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 := one_le_mul_of_one_le_of_one_le (le_max_right K 1) htq
      change 1 ≤ K' * (H + (k : ℝ)) ^ q at h2
      linarith
    _ ≤ a * Real.exp (δ * (H + (k : ℝ))) := by simpa only [mul_comm a] using hlarge''
    _ ≤ a * rBeta n H * (L : ℝ) ^ k := by
      conv_rhs => rw [← Real.exp_log hL₀, ← Real.exp_nat_mul]
      simp only [rBeta, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

end SigmaModel.ScheduleGeometry
