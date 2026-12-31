module

public import Phi44.Defs.S7.Admissible
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The torus of depth `M`, stops and their schedules (paper, Section 3, line 398; Section 8.1, line 1669)

"We fix a small constant `θ`, the even ratio `L/ℓ_M ≥ bθ^{-1/2}`, and a *stop*: a level `1 ≤ n ≤ M` and a last mass
`θ' ∈ [b⁻²θ, θ]`. … at level `m` this is the scheduled mass `t_m = θ' b^{2(m-n)}`." (line 398)

* `IsDepthRatio b θ Q`: `θ > 0`, and `Q = L/ℓ_M` is a positive even number with `(L/ℓ_M)² ≥ b²/θ` (lines 398, 1655). Positivity is
  part of the predicate: `Q` is a ratio of sides, and for `θ ≤ 0` Lean's `b²/θ ≤ 0` would admit `Q = 0`. It is fixed before
  `K`, `A`, `K'`, `g` (line 1655) and the statements quantify over it in that place.
* `levelSide Q b M m = Q b^{M-m} = L/ℓ_m`, the side of the torus `Λ_m` at level `m ≤ M` of the torus of side `L = Q b^M`
  and depth `M` (line 588). Only `m ≤ M` is meaningful: the natural subtraction gives the junk value `Q` for `m > M`. A
  statement about the step from `m` to `m + 1` writes the side at level `m` as
  `b * levelSide Q b M (m + 1)`, the type that `rgStep` and the conditional laws take; for `m < M` it is equal
  to `levelSide Q b M m`.
* `Stop b θ M`: a stop `(n, θ')` of the torus of depth `M` (line 398), with the standing conditions `b ≥ 3` odd (line 588) and
  `θ > 0` (line 398) as fields, so that every stop has a positive schedule (`Stop.sched_pos`).
* `Stop.sched s m = t_m = θ' b^{2(m-n)}` (lines 398, 1669); `m` may exceed `n` (the formula is the same).

The tuned torus (line 445: the stop `n = M`, `θ' = θ`, at the tuned mass `λ_M`) is `Stop.last`; the tuned mass itself is
defined with the flow (`Defs/S8b/Flow.lean`) from Theorem 8.15.
-/

@[expose] public section

namespace Phi44

/-- `θ > 0`, and `Q = L/ℓ_M` is positive and even with `Q² ≥ b²/θ` (paper lines 398 and 1655: "the even number `L/ℓ_M` with
`(L/ℓ_M)² ≥ b²/θ`"). -/
def IsDepthRatio (b : ℕ) (θ : ℝ) (Q : ℕ) : Prop :=
  0 < θ ∧ 0 < Q ∧ Even Q ∧ (b : ℝ) ^ 2 / θ ≤ (Q : ℝ) ^ 2

/-- The side `L/ℓ_m = Q b^{M-m}` of the torus at level `m` of the torus of side `L = Q b^M` (paper line 588). -/
def levelSide (Q b M m : ℕ) : ℕ := Q * b ^ (M - m)

instance (Q b M m : ℕ) [NeZero Q] [NeZero b] : NeZero (levelSide Q b M m) := by
  unfold levelSide; infer_instance

/-- A *stop* `(n, θ')` of the torus of depth `M`: a level `1 ≤ n ≤ M` and a last mass `θ' ∈ [b⁻²θ, θ]` (paper line 398),
for an odd `b ≥ 3` and `θ > 0`. -/
structure Stop (b : ℕ) (θ : ℝ) (M : ℕ) where
  /-- The level `n` of the stop. -/
  n : ℕ
  /-- The last mass `θ'`. -/
  θ' : ℝ
  three_le_b : 3 ≤ b
  odd_b : Odd b
  theta_pos : 0 < θ
  one_le_n : 1 ≤ n
  n_le : n ≤ M
  lower : θ / (b : ℝ) ^ 2 ≤ θ'
  upper : θ' ≤ θ

namespace Stop

variable {b : ℕ} {θ : ℝ} {M : ℕ}

/-- The schedule `t_m = θ' b^{2(m-n)}` of the stop (paper lines 398, 1669). -/
noncomputable def sched (s : Stop b θ M) (m : ℕ) : ℝ :=
  s.θ' * (b : ℝ) ^ (2 * ((m : ℤ) - s.n))

/-- The stop `(M, θ)` of the tuned torus (paper line 445), for `M ≥ 1`, an odd `b ≥ 3` and `θ > 0`. -/
def last (b : ℕ) (θ : ℝ) (M : ℕ) (hM : 1 ≤ M) (hb : 3 ≤ b) (hodd : Odd b) (hθ : 0 < θ) : Stop b θ M where
  n := M
  θ' := θ
  three_le_b := hb
  odd_b := hodd
  theta_pos := hθ
  one_le_n := hM
  n_le := le_rfl
  lower := div_le_self hθ.le (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b)))
  upper := le_rfl

/-- Check of the definition: the mass at the next level is `b²` times the mass (paper line 1659: "Its mass at level `m + 1` is
`b²t`"). -/
theorem sched_succ (s : Stop b θ M) (hb : b ≠ 0) (m : ℕ) : s.sched (m + 1) = (b : ℝ) ^ 2 * s.sched m := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  unfold sched
  rw [show 2 * (((m + 1 : ℕ) : ℤ) - s.n) = 2 * ((m : ℤ) - s.n) + 2 by push_cast; ring, zpow_add₀ hb']
  norm_cast
  ring

/-- Check of the definition: the schedule ends at the last mass, `t_n = θ'`. -/
theorem sched_n (s : Stop b θ M) : s.sched s.n = s.θ' := by
  simp [sched]

/-- The last mass of a stop is positive. -/
theorem θ'_pos (s : Stop b θ M) : 0 < s.θ' :=
  lt_of_lt_of_le (div_pos s.theta_pos (pow_pos (by exact_mod_cast (by have := s.three_le_b; omega : 0 < b)) 2)) s.lower

/-- The schedule of a stop is positive. -/
theorem sched_pos (s : Stop b θ M) (m : ℕ) : 0 < s.sched m :=
  mul_pos s.θ'_pos (zpow_pos (by exact_mod_cast (by have := s.three_le_b; omega : 0 < b)) _)

/-- "On the torus `t_m (L/ℓ_m)² = θ' (L/ℓ_n)² ≥ 1`" (paper line 1669): the infrared condition holds along the schedule. -/
theorem one_le_sched_mul_sq (s : Stop b θ M) {Q m : ℕ} (hQ : IsDepthRatio b θ Q) (hm : m ≤ M) :
    1 ≤ s.sched m * (levelSide Q b M m : ℝ) ^ 2 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (by have := s.three_le_b; omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by have := s.three_le_b; omega : 1 ≤ b)
  obtain ⟨hθ, -, -, hQ2⟩ := hQ
  have hpow : (b : ℝ) ^ (2 * ((m : ℤ) - s.n)) * ((b : ℝ) ^ (M - m)) ^ 2 = (b : ℝ) ^ (2 * (M - s.n)) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hb.ne']
    congr 1
    have := s.n_le
    push_cast [Nat.cast_sub hm, Nat.cast_sub this]
    ring
  have h1 : 1 ≤ s.θ' * (Q : ℝ) ^ 2 := by
    calc (1 : ℝ) = θ / (b : ℝ) ^ 2 * ((b : ℝ) ^ 2 / θ) := by field_simp
      _ ≤ s.θ' * (Q : ℝ) ^ 2 := mul_le_mul s.lower hQ2 (by positivity) s.θ'_pos.le
  calc (1 : ℝ) ≤ s.θ' * (Q : ℝ) ^ 2 * (b : ℝ) ^ (2 * (M - s.n)) := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hb1)
    _ = s.sched m * (levelSide Q b M m : ℝ) ^ 2 := by
      rw [← hpow, sched, levelSide]; push_cast; ring

end Stop

end Phi44
