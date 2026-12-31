module

public import SigmaModel.Proofs.Mob.ProjectionStep.Taylor
public import SigmaModel.Proofs.Mob.ProjectionStep.Geometry

/-! Averaged power estimate for MobProjectionStep at L5319–L5322. -/

public section

namespace SigmaModel.MobProjectionStepTools

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-- The linear part of the power expansion uses the projected angle tensor.
The quadratic remainder costs the mean fourth power of child chords. -/
theorem mean_projection_power (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
      (e : Sph n) (v : ι → Sph n) (w : Amb n), ‖w‖ = 1 → inner ℝ (e : Amb n) w = 0 →
      ∀ s : ℝ,
      let P := mobProjection (e : Amb n)
      let M := (Fintype.card ι : ℝ)⁻¹ • ∑ d, vecMulVec (v d : Amb n) (v d : Amb n)
      let Q := fun d => Matrix.toEuclideanLin (mobProjection (v d : Amb n)) w
      |(Fintype.card ι : ℝ)⁻¹ * (∑ d, (‖Q d‖ ^ 2) ^ r) - (1 - r * s)| ≤
        C * (‖P * M * P - s • P‖ +
          (Fintype.card ι : ℝ)⁻¹ * ∑ d, ‖(v d : Amb n) - (e : Amb n)‖ ^ 4) := by
  obtain ⟨K, hK, ht⟩ := rpow_quadratic_taylor (R := 1) hr le_rfl
  refine ⟨max K r, hK.trans (le_max_left _ _), ?_⟩
  intro n ι _ _ e v w hw he s P M Q
  let c := (Fintype.card ι : ℝ)⁻¹
  let x := fun d => ‖Q d‖ ^ 2
  let E := fun d => x d ^ r - (1 + r * (x d - 1))
  let Z := fun d => ‖(v d : Amb n) - (e : Amb n)‖ ^ 4
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc : c * Fintype.card ι = 1 := by
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  have hE (d : ι) : |E d| ≤ K * Z d := by
    obtain ⟨-, h₁, h₂⟩ := projection_loss e (v d) w hw he
    change 0 ≤ 1 - x d at h₁
    change 1 - x d ≤ ‖(v d : Amb n) - (e : Amb n)‖ ^ 2 at h₂
    have hx : x d ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by linarith⟩
    refine (ht (x d) hx).trans (mul_le_mul_of_nonneg_left ?_ hK)
    calc
      (x d - 1) ^ 2 = (1 - x d) ^ 2 := by ring
      _ ≤ (‖(v d : Amb n) - (e : Amb n)‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ h₁ h₂ 2
      _ = Z d := by dsimp [Z]; ring
  have hAvg : |c * ∑ d, E d| ≤ K * (c * ∑ d, Z d) := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc
      _ ≤ c * ∑ d, |E d| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hc0
      _ ≤ c * ∑ d, K * Z d :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => hE d) hc0
      _ = _ := by rw [← mul_sum]; ring
  have hM : |c * ∑ d, x d - (1 - s)| ≤ ‖P * M * P - s • P‖ :=
    mean_projection_error e v w hw he s
  have hsplit : c * (∑ d, x d ^ r) - (1 - r * s) =
      c * (∑ d, E d) + r * (c * (∑ d, x d) - (1 - s)) := by
    simp only [E, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one, ← mul_sum, mul_sub]
    linear_combination (1 - r) * hc
  change |c * (∑ d, x d ^ r) - (1 - r * s)| ≤ _
  rw [hsplit]
  calc
    _ ≤ |c * ∑ d, E d| + r * |c * (∑ d, x d) - (1 - s)| := by
      simpa only [abs_mul, abs_of_nonneg hr] using
        abs_add_le (c * ∑ d, E d) (r * (c * (∑ d, x d) - (1 - s)))
    _ ≤ K * (c * ∑ d, Z d) + r * ‖P * M * P - s • P‖ :=
      add_le_add hAvg (mul_le_mul_of_nonneg_left hM hr)
    _ ≤ _ := by
      change _ ≤ max K r * (‖P * M * P - s • P‖ + c * ∑ d, Z d)
      rw [mul_add, add_comm (max K r * ‖P * M * P - s • P‖)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
          exact mul_nonneg hc0 (sum_nonneg fun d _ => by dsimp [Z]; positivity)))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end SigmaModel.MobProjectionStepTools
