module

public import SigmaModel.Defs.Mob.Direction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Bounds on the mollified denominator for the projection factors, L5297–L5321. -/

public section

open MeasureTheory

namespace SigmaModel.MobProjectionGramAux

private theorem compact_density {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) :
    HasCompactSupport ρ := by
  refine HasCompactSupport.intro (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc ?_
  intro u hu
  exact hρ.2.2.2.1 u (by rw [← not_le, abs_le]; exact hu)

private theorem denom_integrable {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (c b r : ℝ) :
    Integrable (fun u => max (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b) * ρ u) := by
  have hcont : Continuous ρ := hρ.1.continuous
  have h : Continuous (fun u : ℝ =>
      max (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b) * ρ u) := by
    fun_prop
  exact h.integrable_of_hasCompactSupport (compact_density hρ).mul_left

theorem denom_eq_radius {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) {c b r : ℝ}
    (ha : 0 ≤ c * mobEpsilon b) (hr : 1 - 2 * c * mobEpsilon b ≤ r) :
    mobDenom ρ c b r = r := by
  have hlin : Integrable (fun u : ℝ => u * ρ u) :=
    (continuous_id.mul hρ.1.continuous).integrable_of_hasCompactSupport
      (compact_density hρ).mul_left
  have hz : (∫ u, u * ρ u) = 0 := by
    have h := integral_neg_eq_self (fun u : ℝ => u * ρ u) volume
    have heven : ∀ u, ρ (-u) = ρ u := hρ.2.1
    simp only [heven, neg_mul, integral_neg] at h
    linarith
  unfold mobDenom
  have he : (fun u => max (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b) * ρ u) =
      fun u => (r - c * mobEpsilon b * u) * ρ u := by
    funext u
    by_cases hu : 1 < |u|
    · simp [hρ.2.2.2.1 u hu]
    · rw [max_eq_left]
      have hu' : u ≤ 1 := (le_abs_self u).trans (le_of_not_gt hu)
      nlinarith [mul_le_mul_of_nonneg_left hu' ha]
  rw [he]
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub (hρ.2.2.2.2.1.const_mul r) ((hlin.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hρ.2.2.2.2.2, hz]
  ring

theorem denom_bounds {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) {c b r : ℝ}
    (ha : 0 ≤ c * mobEpsilon b) (hr : r ≤ 1) :
    1 - 3 * c * mobEpsilon b ≤ mobDenom ρ c b r ∧ mobDenom ρ c b r ≤ 1 := by
  have hi := denom_integrable hρ c b r
  have hρi := hρ.2.2.2.2.1
  have hmono : Monotone (mobDenom ρ c b) := by
    intro x y hxy
    apply integral_mono (denom_integrable hρ c b x) (denom_integrable hρ c b y)
    intro u
    exact mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_right hxy _) le_rfl)
      (hρ.2.2.1 u)
  have hlow : (∫ u, (1 - 3 * c * mobEpsilon b) * ρ u) ≤ mobDenom ρ c b r :=
    integral_mono (hρi.const_mul _) hi fun u =>
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hρ.2.2.1 u)
  have hEq : mobDenom ρ c b 1 = 1 := denom_eq_radius hρ ha (by linarith)
  rw [integral_const_mul, hρ.2.2.2.2.2, mul_one] at hlow
  exact ⟨hlow, (hmono hr).trans_eq hEq⟩

theorem denom_lipschitz {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (c b r s : ℝ) :
    |mobDenom ρ c b r - mobDenom ρ c b s| ≤ |r - s| := by
  unfold mobDenom
  rw [← integral_sub (denom_integrable hρ _ _ _) (denom_integrable hρ _ _ _)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (fun u : ℝ =>
    max (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b) * ρ u -
      max (s - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b) * ρ u)).trans ?_
  have hi := (denom_integrable hρ c b r).sub (denom_integrable hρ c b s)
  calc
    _ ≤ ∫ u, |r - s| * ρ u := by
      apply integral_mono hi.norm (hρ.2.2.2.2.1.const_mul _)
      intro u
      change |max (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b) * ρ u -
        max (s - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b) * ρ u| ≤ _
      rw [← sub_mul, abs_mul, abs_of_nonneg (hρ.2.2.1 u)]
      apply mul_le_mul_of_nonneg_right _ (hρ.2.2.1 u)
      have h := abs_max_sub_max_le_abs (r - c * mobEpsilon b * u)
        (s - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b)
      rwa [show r - c * mobEpsilon b * u - (s - c * mobEpsilon b * u) = r - s by ring] at h
    _ = _ := by rw [integral_const_mul, hρ.2.2.2.2.2, mul_one]

end SigmaModel.MobProjectionGramAux

