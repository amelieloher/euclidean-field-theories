module

public import Phi44.Defs.S8b.Flow
import Mathlib.Tactic.Linarith

/-! The scheduled masses and the coefficient bound along a stop. -/

namespace Phi44.Proofs

/-- At or before the stop the scheduled mass is positive and is at most
the upper mass parameter. -/
public theorem shooting_sched_mem {b M : ℕ} {θ : ℝ} (s : Stop b θ M) {k : ℕ} (hk : k ≤ s.n) :
    s.sched k ∈ Set.Ioc 0 θ := by
  refine ⟨s.sched_pos k, ?_⟩
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := s.three_le_b; omega)
  have he : 2 * ((k : ℤ) - s.n) ≤ 0 := by
    have hh : (k : ℤ) ≤ s.n := by exact_mod_cast hk
    omega
  have hpow : (b : ℝ) ^ (2 * ((k : ℤ) - s.n)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ hb he
  rw [Stop.sched]
  exact (mul_le_of_le_one_right s.θ'_pos.le hpow).trans s.upper

/-- Earlier levels retain even side length when the depth ratio is even. -/
public theorem shooting_levelSide_even {b Q M k : ℕ} (hQ : Even Q) : Even (levelSide Q b M k) :=
  hQ.mul_right _

end Phi44.Proofs
