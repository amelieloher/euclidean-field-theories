module

public import Phi44.Defs.S8a.Stop
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-!
# The mass and finite-size cutoff in Steps 2 and 3

The output mass is in the scheduled fitting range. The infrared
condition from the stop converts the finite-volume exponential in
Lemma 8.3 to a quadratic mass error (paper line 2063).
-/

namespace Phi44.Proofs

variable {b M : ℕ} {θ : ℝ}

/-- The scheduled mass is at most `θ` through the stop, and the next
mass after a level before the stop satisfies the infrared condition. -/
public theorem stepA_outputMass (s : Stop b θ M) {Q m : ℕ} (hQ : IsDepthRatio b θ Q)
    (hm : m < s.n) :
    s.sched (m + 1) ∈ Set.Ioc 0 θ ∧
      1 ≤ s.sched (m + 1) * (levelSide Q b M (m + 1) : ℝ) ^ 2 := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := s.three_le_b; omega)
  refine ⟨⟨s.sched_pos _, ?_⟩, s.one_le_sched_mul_sq hQ (by have := s.n_le; omega)⟩
  have hz : 2 * ((((m + 1 : ℕ) : ℤ)) - s.n) ≤ 0 := by omega
  exact (mul_le_of_le_one_right s.θ'_pos.le (zpow_le_one_of_nonpos₀ hb hz)).trans s.upper

/-- Write the decay estimate of line 2063 in terms of the mass and side
at the same level. -/
public theorem stepA_finiteSize_le {c t N : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hsize : 1 ≤ t * N ^ 2) : Real.exp (-c * N) ≤ (24 / c ^ 4) * t ^ 2 := by
  have hexp : (c * N) ^ 4 / 24 ≤ Real.exp (c * N) := by
    have h := Real.pow_div_factorial_le_exp (c * N) (by positivity : 0 ≤ c * N) 4
    norm_num [Nat.factorial] at h
    exact h
  have hsq : 1 ≤ t ^ 2 * N ^ 4 := by
    simpa only [one_pow, mul_pow, ← pow_mul, Nat.reduceMul] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hsize 2
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    1 ≤ t ^ 2 * N ^ 4 := hsq
    _ = ((24 / c ^ 4) * t ^ 2) * ((c * N) ^ 4 / 24) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end Phi44.Proofs
