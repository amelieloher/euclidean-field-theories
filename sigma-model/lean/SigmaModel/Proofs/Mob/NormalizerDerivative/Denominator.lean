module

public import SigmaModel.Defs.Mob.Direction
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Exact range of the mollified denominator

The value and derivative at and above the threshold in L5297–L5308.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SigmaModel

namespace MobNormalizerDerivative

private theorem compact_density {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) :
    HasCompactSupport ρ := by
  refine HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc ?_
  intro u hu
  exact hρ.2.2.2.1 u (by
    rw [← not_le, abs_le]
    exact hu)

/-- The mollified denominator agrees with the radius on the exact range. -/
theorem denom_eq {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) {c b r : ℝ}
    (ha : 0 ≤ c * mobEpsilon b) (hr : 1 - 2 * c * mobEpsilon b ≤ r) :
    mobDenom ρ c b r = r := by
  have hi : Integrable (fun u : ℝ => u * ρ u) :=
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
  rw [integral_sub (hρ.2.2.2.2.1.const_mul r) ((hi.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hρ.2.2.2.2.2, hz]
  ring

/-- Differentiation in the exact range includes the endpoint of the range. -/
theorem denom_hasDerivAt {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) {c b r : ℝ}
    (ha : 0 < c * mobEpsilon b) (hr : 1 - 2 * c * mobEpsilon b ≤ r) :
    HasDerivAt (mobDenom ρ c b) 1 r := by
  let a := c * mobEpsilon b
  let F := fun (s u : ℝ) => max (s - a * u) (1 - 3 * a) * ρ u
  have hcont (s : ℝ) : Continuous (F s) := by
    have hc := hρ.1.continuous
    dsimp [F]
    fun_prop
  have hint : Integrable (F r) :=
    (hcont r).integrable_of_hasCompactSupport (compact_density hρ).mul_left
  have hlip (u : ℝ) : LipschitzWith (Real.nnabs (ρ u)) (fun s => F s u) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [F, Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs]
    have h := abs_max_sub_max_le_abs (x - a * u) (y - a * u) (1 - 3 * a)
    have he : x - a * u - (y - a * u) = x - y := by ring
    rw [he] at h
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right h (abs_nonneg (ρ u))
  have hd : ∀ᵐ u : ℝ ∂volume, HasDerivAt (fun s => F s u) (ρ u) r := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with u hu
    by_cases huv : 1 < |u|
    · simpa [F, hρ.2.2.2.1 u huv] using (hasDerivAt_const r (0 : ℝ))
    · have hl : u < 1 := lt_of_le_of_ne ((le_abs_self u).trans (le_of_not_gt huv)) hu
      have hstrict : 1 - 3 * a < r - a * u := by
        have h := mul_lt_mul_of_pos_left hl ha
        dsimp [a] at *
        linarith
      have he : (fun s => F s u) =ᶠ[𝓝 r] fun s => (s - a * u) * ρ u := by
        filter_upwards [(isOpen_lt continuous_const
          (continuous_id.sub continuous_const)).mem_nhds hstrict] with s hs
        exact congrArg (fun v => v * ρ u) (max_eq_left (le_of_lt hs))
      simpa only [one_mul] using
        (((hasDerivAt_id r).sub_const (a * u)).mul_const (ρ u)).congr_of_eventuallyEq he
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip
    (s := univ) (bound := ρ) (F := F) (F' := ρ) (x₀ := r)
    univ_mem (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    hint hρ.2.2.2.2.1.aestronglyMeasurable
    (ae_of_all _ fun u => (hlip u).lipschitzOnWith) hρ.2.2.2.2.1 hd).2
  rw [hρ.2.2.2.2.2] at h
  have he : mobDenom ρ c b = fun x => ∫ u, F x u := by
    funext x
    unfold mobDenom F a
    simp only [mul_assoc]
  rw [he]
  exact h

end MobNormalizerDerivative

end SigmaModel
