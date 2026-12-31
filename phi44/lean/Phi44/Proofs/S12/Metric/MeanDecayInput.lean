module

public import Phi44.Proofs.S12.Metric.FieldSize
import all Phi44.Proofs.S12.Metric.FieldVariation
import Phi44.Proofs.S7.Coercive.Geometry

/-!
# First absolute moments of fine form entries

For Step 6, paper lines 4009–4011, the first moment retains the
induction rate. The fluctuation from the zero-field value is
averaged at its stronger rate before adding the mean.
-/

open Filter MeasureTheory Finset Real

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]

/-- First absolute moment of a fine form entry, with the rate
of the mean bound preserved. -/
public theorem metric_fine_first_moment {r B E C : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (x y : TorusSite N)
    (f : TorusField N → ℝ) (hf : Differentiable ℝ f)
    (hpartial : ∀ φ u, |sitePartial u f φ| ≤ B * envGrowth r 1 ![u, x, y] (fun w => φ w / 2))
    (hExp : ∀ u : TorusSite N, Integrable (fun φ => exp |φ u|) μ)
    (hE' : ∀ u : TorusSite N, ∫ φ, exp |φ u| ∂μ ≤ E)
    (hmean : |∫ φ, f φ ∂μ| ≤ C * exp (-(r / 4) * torusDist x y)) :
    let D := 2 * convexExpMass r * B * (E * convexExpMass r * convexExpMass (r / 2))
    Integrable f μ ∧ ∫ φ, |f φ| ∂μ ≤ (C + 2 * D) * exp (-(r / 4) * torusDist x y) := by
  intro D
  let G := fun φ => f φ - f 0
  let M := ∫ φ, f φ ∂μ
  let A := 2 * convexExpMass r * B
  have hA : 0 ≤ A := by
    have hh := (convexExpMass_pos hr).le
    dsimp only [A]
    positivity
  have hD : 0 ≤ D := by
    have hh := (convexExpMass_pos hr).le
    have hi := (convexExpMass_pos (half_pos hr)).le
    dsimp only [D]
    positivity
  have h := transfer_field_variation_mean hr hB x y f hf hpartial μ hExp hE'
  have hg : Integrable G μ := h.1.sub (integrable_const _)
  have he := transfer_envGrowth_integral hr μ hExp hE' x y
  have hg' : ∫ φ, |G φ| ∂μ ≤ D * exp (-(r / 2) * torusDist x y) := by
    have hi := integral_mono hg.abs (he.1.const_mul A)
      (fun φ => transfer_field_variation hr hB x y f hf hpartial φ)
    rw [integral_const_mul] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left he.2 hA).trans_eq (by dsimp only [A, D]; ring))
  have hd : D * exp (-(r / 2) * torusDist x y) ≤ D * exp (-(r / 4) * torusDist x y) := by
    apply mul_le_mul_of_nonneg_left _ hD
    exact exp_le_exp.mpr (by nlinarith only [mul_nonneg hr.le (coercive_dist_nonneg x y)])
  have hconst : |f 0| ≤ (C + D) * exp (-(r / 4) * torusDist x y) := by
    have hh : f 0 = M - (M - f 0) := by ring
    rw [hh]
    exact ((abs_sub _ _).trans (add_le_add hmean (h.2.trans hd))).trans_eq (by ring)
  refine ⟨h.1, ?_⟩
  have hP (φ) : |f φ| ≤ |G φ| + |f 0| := by
    rw [← sub_add_cancel (f φ) (f 0)]
    simpa only [G, sub_add_cancel] using abs_add_le (G φ) (f 0)
  have hi := integral_mono h.1.abs (hg.abs.add (integrable_const |f 0|)) hP
  change (∫ φ, |f φ| ∂μ) ≤ ∫ φ, |G φ| + |f 0| ∂μ at hi
  rw [integral_add hg.abs (integrable_const _), integral_const, probReal_univ, one_smul] at hi
  exact hi.trans ((add_le_add (hg'.trans hd) hconst).trans_eq (by ring))

end Phi44.Proofs
