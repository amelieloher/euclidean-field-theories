module

public import Phi44.Defs.S7.Capacity
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Positivity

/-!
# The multiplier `1`

`ρ = 1` is a multiplier (`ψ = 0`, `ζ' = 0`): the case of `e.mixcoer` used in Lemma 12.1.
-/

namespace Phi44.Proofs

/-- The constant multiplier `1`. -/
public theorem oneLink_isMultiplier_one (b : ℕ) [NeZero b] {N : ℕ} [NeZero N] {c₀ ζ : ℝ} (hc₀ : 0 ≤ c₀) (hζ : 0 ≤ ζ) :
    IsMultiplier b c₀ ζ (fun _ : TorusSite N => (1 : ℝ)) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  refine ⟨fun _ => 0, 0, 0, fun x y => ?_, le_rfl, hζ, fun x => by simp⟩
  have := coercive_dist_nonneg x y
  show |(0 : ℝ) - 0| ≤ _
  rw [sub_self, abs_zero]
  positivity

end Phi44.Proofs
