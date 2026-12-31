module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite transient and uniform geometric bound of Lemma 8.20,
paper lines 2574–2580. -/

namespace Phi44.Proofs.Odd

/-- If the estimates can be propagated from the next rate and growth, a
finite number of such propagations reaches the canonical regime. -/
public theorem propagate_to_canonical {R : ℝ} (hR : 0 < R)
    (P : ℝ → ℝ → Prop) (hCanonical : P R 1)
    (hStep : ∀ r ∈ Set.Ioc (0 : ℝ) R, ∀ a : ℝ, 1 ≤ a →
      P (min (2 * r) R) (max (a / 2) 1) → P r a) :
    ∀ r ∈ Set.Ioc (0 : ℝ) R, ∀ a : ℝ, 1 ≤ a → P r a := by
  have H (k : ℕ) : ∀ r ∈ Set.Ioc (0 : ℝ) R, ∀ a : ℝ, 1 ≤ a →
      R ≤ r * (2 : ℝ) ^ k → a ≤ (2 : ℝ) ^ k → P r a := by
    induction k with
    | zero =>
      intro r hr a ha h₁ h₂
      rw [pow_zero, mul_one] at h₁
      rw [pow_zero] at h₂
      rwa [le_antisymm hr.2 h₁, le_antisymm h₂ ha]
    | succ k ih =>
      intro r hr a ha h₁ h₂
      apply hStep r hr a ha
      apply ih (min (2 * r) R) ⟨lt_min (by positivity [hr.1]) hR, min_le_right _ _⟩
        (max (a / 2) 1) (le_max_right _ _)
      · rw [min_mul_of_nonneg _ _ (by positivity), le_min_iff]
        rw [pow_succ] at h₁
        constructor
        · nlinarith only [h₁]
        · exact le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))
      · rw [max_le_iff]
        rw [pow_succ] at h₂
        exact ⟨by linarith only [h₂], one_le_pow₀ (by norm_num)⟩
  intro r hr a ha
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (R / r) a) (by norm_num : (1 : ℝ) < 2)
  exact H k r hr a ha
    (by simpa only [mul_comm r] using (div_le_iff₀ hr.1).mp ((le_max_left _ _).trans hk.le))
    ((le_max_right _ _).trans hk.le)

end Phi44.Proofs.Odd
