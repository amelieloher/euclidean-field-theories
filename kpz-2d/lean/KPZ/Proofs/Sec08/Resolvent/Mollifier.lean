module

import KPZ.Proofs.DiskProblem.Potential
public import KPZ.Defs.Mollifier
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The density of one interaction

Positivity, support, mass and the maximum at zero for the density in
Step 2 of the proof of Lemma 8.4.
-/

open MeasureTheory
open scoped ENNReal Convolution ContDiff

namespace KPZ

variable (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}

public theorem resolvent_rescale_autocorr_nonneg (x : Plane) :
    0 ≤ rescale d η.autocorr x := by
  have h : 0 ≤ η.autocorr (d⁻¹ • x) := integral_nonneg fun y =>
    mul_nonneg (η.nonneg y) (η.nonneg _)
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) h

public theorem resolvent_rescale_autocorr_vanishes (hd : 0 < d) {x : Plane}
    (hx : d / 4 < ‖x‖) : rescale d η.autocorr x = 0 := by
  have hh : 1 / 4 < ‖d⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul, lt_div_iff₀ hd]
    linarith
  rw [rescale, η.autocorr_eq_zero_of_lt hh, mul_zero]

public theorem resolvent_continuous_rescale_autocorr (d : ℝ) :
    Continuous (rescale d η.autocorr) :=
  continuous_const.mul ((KPZ.DiskProblem.contDiff_diskAutocorr η).continuous.comp
    (continuous_const_smul d⁻¹))

public theorem resolvent_lintegral_rescale_autocorr (hd : 0 < d) :
    (∫⁻ x, ENNReal.ofReal (rescale d η.autocorr x)) = 1 := by
  have hcomp : HasCompactSupport (rescale d η.autocorr) := by
    refine HasCompactSupport.intro' (isCompact_closedBall 0 (d / 4)) Metric.isClosed_closedBall ?_
    intro x hx
    apply resolvent_rescale_autocorr_vanishes η hd
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hi : Integrable (rescale d η.autocorr) := (resolvent_continuous_rescale_autocorr η d).integrable_of_hasCompactSupport hcomp
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (resolvent_rescale_autocorr_nonneg η))]
  change ENNReal.ofReal (∫ x, (d ^ 2)⁻¹ * η.autocorr (d⁻¹ • x)) = _
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume η.autocorr _
    (hR := (inv_nonneg.mpr hd.le)), finrank_euclideanSpace_fin, η.integral_autocorr,
    smul_eq_mul, ← inv_pow, mul_one, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hd.ne')),
    ENNReal.ofReal_one]

public theorem resolvent_continuous_periodize_autocorr (hd : 0 < d) (hl : 0 < l) :
    Continuous (periodize l (rescale d η.autocorr)) :=
  (Foundations.Profile.contDiff_periodize hl (contDiff_const.mul
    ((KPZ.DiskProblem.contDiff_diskAutocorr η).comp (contDiff_const_smul d⁻¹)))
    (fun _ => resolvent_rescale_autocorr_vanishes η hd)).continuous

public theorem resolvent_periodize_autocorr_bounds (hd : 0 < d) (hl : 0 < l)
    (hdl : ENNReal.ofReal d ≤ l) (x : Plane) :
    0 ≤ periodize l (rescale d η.autocorr) x ∧
      periodize l (rescale d η.autocorr) x ≤ rescale d η.autocorr 0 := by
  let f := periodize l (rescale d η)
  have hn (z : Plane) : 0 ≤ f z :=
    tsum_nonneg fun _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) (η.nonneg _)
  have hh (a b : Plane) : IntegrableOn (fun y => f (a - y) * f (b - y)) (cell l) :=
    Foundations.Profile.integrableOn_cell_prod hl (Foundations.Profile.contDiff_rescale η d)
      (fun _ => Foundations.Profile.rescale_vanishes η hd) a b
  have hp : pairPotential η d 1 = rescale d η.autocorr := by
    funext y
    simp only [pairPotential, one_mul]
  have hρ (a b : Plane) :
      (∫ y in cell l, f (a - y) * f (b - y)) = periodize l (rescale d η.autocorr) (a - b) := by
    simpa only [hp, mul_one] using
      Foundations.Profile.integral_cell_rescale η hd hl 1 a b
  have hz : periodize l (rescale d η.autocorr) 0 = rescale d η.autocorr 0 := by
    simpa only [hp] using periodize_pairPotential_zero η 1 hd hdl
  have hleft := hρ x 0
  have hright := hρ x x
  rw [sub_zero] at hleft
  rw [sub_self] at hright
  rw [← hleft, ← hz, ← hright]
  refine ⟨integral_nonneg (fun y => mul_nonneg (hn _) (hn _)), ?_⟩
  have hi := integral_mono (hh x 0) (((hh x x).add (hh 0 0)).div_const 2) fun y => by
    change f (x - y) * f (0 - y) ≤ (f (x - y) * f (x - y) + f (0 - y) * f (0 - y)) / 2
    nlinarith only [sq_nonneg (f (x - y) - f (0 - y))]
  have he : (∫ y in cell l, f (0 - y) * f (0 - y)) =
      ∫ y in cell l, f (x - y) * f (x - y) := by rw [hρ, hρ, sub_self, sub_self]
  simpa only [Pi.add_apply, integral_div, integral_add (hh x x) (hh 0 0), he,
    add_self_div_two] using hi

public theorem resolvent_summable_autocorr (hd : 0 < d) (x : Plane) :
    Summable (fun β : lattice l => rescale d η.autocorr (x - β)) := by
  by_cases hl : l.toReal = 0
  · have hlat : lattice l = {0} := by ext y; simp [lattice, hl]
    rw [hlat]
    exact Summable.of_finite
  · classical
    obtain ⟨B, hB⟩ := Foundations.Profile.periodize_eq_sum_on_ball hl (S := ‖x‖)
      (fun _ => resolvent_rescale_autocorr_vanishes η hd)
    exact summable_of_ne_finset_zero fun β hβ => hB x le_rfl β hβ

end KPZ
