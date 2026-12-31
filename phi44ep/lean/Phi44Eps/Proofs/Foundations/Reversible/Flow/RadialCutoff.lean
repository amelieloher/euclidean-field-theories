module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Radial projection for the finite-horizon diffusion construction

The cutoff of the drift used to exclude an explosion.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set Metric
open scoped NNReal

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial projection onto the closed ball centered at zero. -/
@[expose] noncomputable def semigroupRadialCutoff (R : ℝ) (_hR : 0 < R) (x : E) : E :=
  (R / max R ‖x‖) • x

/-- The radial projection lies in the prescribed closed ball. -/
theorem semigroupRadialCutoff_norm_le {R : ℝ} (hR : 0 < R) (x : E) :
    ‖semigroupRadialCutoff R hR x‖ ≤ R := by
  have hp := hR.trans_le (le_max_left R ‖x‖)
  rw [semigroupRadialCutoff, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hp.le)]
  calc
    R / max R ‖x‖ * ‖x‖ ≤ R / max R ‖x‖ * max R ‖x‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hR.le hp.le)
    _ = _ := div_mul_cancel₀ _ hp.ne'

/-- The projection does not increase distance from the center. -/
theorem semigroupRadialCutoff_norm_le_self {R : ℝ} (hR : 0 < R) (x : E) :
    ‖semigroupRadialCutoff R hR x‖ ≤ ‖x‖ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [semigroupRadialCutoff, max_eq_left hx, div_self hR.ne', one_smul]
  · exact (semigroupRadialCutoff_norm_le hR x).trans (le_of_not_ge hx)

/-- The radial projection fixes the closed ball. -/
theorem semigroupRadialCutoff_eq {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    semigroupRadialCutoff R hR x = x := by
  rw [semigroupRadialCutoff, max_eq_left hx, div_self hR.ne', one_smul]

/-- The radial projection is Lipschitz in any real normed space. -/
theorem semigroupRadialCutoff_lipschitz {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (semigroupRadialCutoff R hR : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_ofNat, dist_eq_norm]
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · rw [norm_sub_rev (semigroupRadialCutoff R hR x), norm_sub_rev x]
    exact this y x (le_of_not_ge hxy)
  let a := max R ‖x‖
  let b := max R ‖y‖
  have ha : 0 < a := hR.trans_le (le_max_left _ _)
  have hb : 0 < b := hR.trans_le (le_max_left _ _)
  have hab : a ≤ b := max_le_max_left _ hxy
  have hd : 0 ≤ R / a - R / b := sub_nonneg.mpr (div_le_div_of_nonneg_left hR.le ha hab)
  have hB : R / b ≤ 1 := (div_le_one hb).2 (le_max_left _ _)
  have hn : (R / a - R / b) * ‖x‖ ≤ b - a := by
    calc
      _ ≤ (R / a - R / b) * a := mul_le_mul_of_nonneg_left (le_max_right _ _) hd
      _ = (R / b) * (b - a) := by field_simp [ha.ne', hb.ne']
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hab)
  have hm : b - a ≤ ‖x - y‖ := by
    have hh := ((LipschitzWith.id (α := ℝ)).max_const R).dist_le_mul ‖y‖ ‖x‖
    simp only [id_eq, NNReal.coe_one, one_mul, dist_eq_norm, max_comm _ R,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
    calc
      b - a ≤ |b - a| := le_abs_self _
      _ ≤ ‖y‖ - ‖x‖ := hh
      _ ≤ ‖x - y‖ := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hxy), norm_sub_rev y x] using
          abs_norm_sub_norm_le y x
  change ‖(R / a) • x - (R / b) • y‖ ≤ _
  rw [show (R / a) • x - (R / b) • y =
    (R / b) • (x - y) + (R / a - R / b) • x by rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hb.le), Real.norm_of_nonneg hd]
  linarith only [mul_le_mul_of_nonneg_right hB (norm_nonneg (x - y)), hn, hm]

end Phi44Eps.Proofs.Reversible.Flow
