module

public import YMFlow.M1.Proofs.Backstep.Event
public import YMFlow.M1.Proofs.Backstep.Asym
public import YMFlow.M1.Proofs.Backstep.Small
import YMFlow.Lib.Misc.PJ1

/-!
# Backstep, helper: the setting of Definition 6.6 for Statement 8.7 (Step 2 of the note)

From the bounds of Statement 8.4 at the level `m'+1`: the event `𝒰 = {SmallPlaqT R t'}`, with centre
`0`, radius `R = ⌈x⁶⌉`, the tree gauge of the cube and `D = 10`, is a setting of Definition 6.6.
-/

open scoped ENNReal

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory YMFlow

variable {N : ℕ}

theorem poly_ten {x ℓ : ℝ} (hx : 10 ≤ x) (hℓ : 9 / 10 * x ≤ ℓ) :
    2 * x ^ 6 + 3 ≤ ℓ ^ 10 ∧ Real.sqrt 2 * x ^ 9 ≤ ℓ ^ 10 ∧ 1 ≤ ℓ ^ 10 := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : (9 / 10 * x) ^ 10 ≤ ℓ ^ 10 := pow_le_pow_left₀ (by positivity) hℓ 10
  have h2 : (9 / 10 * x) ^ 10 = (9 / 10) ^ 10 * x ^ 10 := by ring
  have h3 : (1 / 3 : ℝ) ≤ (9 / 10) ^ 10 := by norm_num
  have hx6 : 1 ≤ x ^ 6 := one_le_pow₀ (by linarith)
  have hx9 : 0 ≤ x ^ 9 := by positivity
  have h4 : 10 * x ^ 9 ≤ x ^ 10 := by
    rw [show x ^ 10 = x * x ^ 9 by ring]; gcongr
  have h5 : 10 * x ^ 6 ≤ x ^ 9 := by
    rw [show x ^ 9 = x ^ 3 * x ^ 6 by ring]
    have : 10 ≤ x ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hx 3]
    gcongr
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hb : (1 / 3) * x ^ 10 ≤ ℓ ^ 10 := by
    calc (1 / 3) * x ^ 10 ≤ (9 / 10) ^ 10 * x ^ 10 := by gcongr
      _ ≤ _ := by rw [← h2]; exact h1
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

variable {ε : ℝ} {K : Construction N ε}

end YMFlow.M1.Backstep
