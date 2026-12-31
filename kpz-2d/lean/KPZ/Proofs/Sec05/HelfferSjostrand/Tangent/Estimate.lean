module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Tangent.Kernel
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stability of the normalized kernel averages

The change in the kernel averages used in (2.4) is linear in the supremum distance
between the initial heights.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.FlowTangent

private theorem exp_sub_le (a b : ℝ) (hab : a ≤ b) :
    Real.exp b - Real.exp a ≤ (b - a) / 2 * (Real.exp b + Real.exp a) := by
  let f (z : ℝ) := (z - 2) * Real.exp z + z + 2
  let g (z : ℝ) := (z - 1) * Real.exp z + 1
  have dg (z : ℝ) : HasDerivAt g (z * Real.exp z) z := by
    change HasDerivAt (fun x => (x - 1) * Real.exp x + 1) _ z
    convert (((hasDerivAt_id z).sub_const 1).mul (Real.hasDerivAt_exp z)).add_const 1 using 1
    · rfl
    · change z * Real.exp z = 1 * Real.exp z + (z - 1) * Real.exp z
      ring
  have df (z : ℝ) : HasDerivAt f (g z) z := by
    change HasDerivAt (fun x => (x - 2) * Real.exp x + x + 2) _ z
    convert ((((hasDerivAt_id z).sub_const 2).mul (Real.hasDerivAt_exp z)).add
      (hasDerivAt_id z)).add_const 2 using 1
    · rfl
    · change (z - 1) * Real.exp z + 1 = 1 * Real.exp z + (z - 2) * Real.exp z + 1
      ring
  have hg : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ => (dg z).continuousAt.continuousWithinAt)
      (fun z _ => (dg z).differentiableAt.differentiableWithinAt) (fun z hz => by
        rw [(dg z).deriv]
        exact mul_nonneg (interior_subset hz) (Real.exp_pos _).le)
  have hf : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ => (df z).continuousAt.continuousWithinAt)
      (fun z _ => (df z).differentiableAt.differentiableWithinAt) (fun z hz => by
        rw [(df z).deriv]
        have h := hg (show (0 : ℝ) ∈ Ici 0 from le_rfl) (interior_subset hz) (interior_subset hz)
        simpa [g] using h)
  have h := hf (show (0 : ℝ) ∈ Ici 0 from le_rfl) (sub_nonneg.mpr hab) (sub_nonneg.mpr hab)
  have hz : 0 ≤ f (b - a) := by simpa [f] using h
  have hm := mul_nonneg hz (Real.exp_pos a).le
  have he : Real.exp (b - a) * Real.exp a = Real.exp b := by
    rw [← Real.exp_add, sub_add_cancel]
  dsimp [f] at hm
  rw [add_mul, add_mul, mul_assoc, he] at hm
  linarith only [hm]

private theorem abs_exp_sub_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| / 2 * (Real.exp a + Real.exp b) := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_sub_le b a h
  · rw [abs_sub_comm (Real.exp a), abs_sub_comm a,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h), add_comm (Real.exp a)]
    exact exp_sub_le a b h

namespace KernelData

variable {l : ℝ≥0∞} {F : Height → Height} (D : KernelData l F)

/-- The normalized kernel densities differ by at most their sum times the initial distance. -/
private theorem density_sub_le (h h' : Height) (hp : IsPeriodic l h) (hp' : IsPeriodic l h')
    (y x : Plane) :
    |D.density h' y x - D.density h y x| ≤
      ‖toPeriodic l h' - toPeriodic l h‖ * (D.density h' y x + D.density h y x) := by
  let δ := ‖toPeriodic l h' - toPeriodic l h‖
  have hi (z : Plane) : |h' z - h z| ≤ δ := by
    have e := PeriodicHeight.abs_apply_le_norm (toPeriodic l h' - toPeriodic l h) z
    change |(toPeriodic l h').1 z - (toPeriodic l h).1 z| ≤ δ at e
    rwa [PeriodicHeight.toPeriodic_apply D.period_pos D.period_lt_top h'.continuous hp',
      PeriodicHeight.toPeriodic_apply D.period_pos D.period_lt_top h.continuous hp] at e
  have ho : |F h' y - F h y| ≤ δ := by
    apply abs_le.mpr
    constructor
    · have h₁ := D.compare h' h δ hp' hp (fun z => by linarith [(abs_le.mp (hi z)).1]) y
      linarith only [h₁]
    · have h₁ := D.compare h h' δ hp hp' (fun z => by linarith [(abs_le.mp (hi z)).2]) y
      linarith only [h₁]
  have hd : |(h' x - F h' y) - (h x - F h y)| / 2 ≤ δ := by
    rw [show (h' x - F h' y) - (h x - F h y) = (h' x - h x) - (F h' y - F h y) by ring]
    linarith only [abs_sub (h' x - h x) (F h' y - F h y), hi x, ho]
  unfold density
  rw [← mul_sub, abs_mul, abs_of_pos (D.positive_kernel _), ← mul_add]
  calc
    _ ≤ D.kernel (x, y) * (|(h' x - F h' y) - (h x - F h y)| / 2 *
        (Real.exp (h' x - F h' y) + Real.exp (h x - F h y))) :=
      mul_le_mul_of_nonneg_left (abs_exp_sub_le _ _) (D.positive_kernel _).le
    _ ≤ _ := by
      rw [mul_left_comm δ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
        (D.positive_kernel _).le

/-- Averages of `a` under the kernel laws at `h'` and `h` differ by at most `2 ‖h' - h‖∞ ‖a‖`. The
two densities each have mass one. -/
theorem law_sub_le (h h' : Height) (hp : IsPeriodic l h) (hp' : IsPeriodic l h')
    (a : PeriodicHeight l) (y : Plane) :
    |(∫ x, a.1 x ∂D.law h' y) - ∫ x, a.1 x ∂D.law h y| ≤
      (2 * ‖toPeriodic l h' - toPeriodic l h‖) * ‖a‖ := by
  let δ := ‖toPeriodic l h' - toPeriodic l h‖
  have hi := D.integrable_density_mul h y a.1.continuous
  have hi' := D.integrable_density_mul h' y a.1.continuous
  have hd := D.integrable_density_mul h y continuous_const (a := fun _ => (1 : ℝ))
  have hd' := D.integrable_density_mul h' y continuous_const (a := fun _ => (1 : ℝ))
  simp only [mul_one] at hd hd'
  rw [D.law_integral, D.law_integral, ← integral_sub hi' hi, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in cell l, (δ * ‖a‖) * (D.density h' y x + D.density h y x) := by
      apply norm_integral_le_of_norm_le ((hd'.add hd).const_mul _)
      exact ae_of_all _ fun x => by
        change ‖D.density h' y x * a.1 x - D.density h y x * a.1 x‖ ≤ _
        rw [← sub_mul, Real.norm_eq_abs, abs_mul,
          mul_right_comm δ ‖a‖]
        exact mul_le_mul (D.density_sub_le h h' hp hp' y x)
          (PeriodicHeight.abs_apply_le_norm a x) (abs_nonneg _) (by
            exact mul_nonneg (norm_nonneg _) (add_nonneg (D.density_pos h' y x).le
              (D.density_pos h y x).le))
    _ = _ := by
      rw [integral_const_mul, integral_add hd' hd, D.density_integral h' hp' y,
        D.density_integral h hp y]
      ring

end KernelData
end KPZ.Foundations.FlowTangent
