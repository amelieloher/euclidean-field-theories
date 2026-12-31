module

public import SigmaModel.Proofs.Drift.TorusMatch.RotatedTangent
public import SigmaModel.Proofs.Drift.TorusMatch.OuterPolynomial
import all SigmaModel.Proofs.Drift.TorusMatch.RotatedTangent
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The first derivative in the squared chart scale, L2236
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter
open scoped Topology

variable {Y : Type} [Fintype Y] {d : ℕ}

/-- The relative tangent field and its first squared-scale derivative. -/
def relativeField (v : Y → Amb d) (o : Y) : Y → Amb d := fun y => v y-v o

noncomputable def relativeVelocity (v : Y → Amb d) (o : Y) : Y → Amb d :=
  fun y => ((‖v y‖^2-inner ℝ (v o) (v y))/2) • v o

noncomputable def relativePath (v : Y → Amb d) (o : Y) (t : ℝ) : Y → Amb d :=
  fun y => rotatedTangentSq (v o) (v y) t

omit [Fintype Y] in
theorem relativePath_zero (v : Y → Amb d) (o : Y) :
    relativePath v o 0 = relativeField v o := by
  funext y
  exact rotatedTangentSq_zero _ _

theorem relativePath_smooth (v : Y → Amb d) (o : Y) :
    ContDiffAt ℝ 2 (relativePath v o) 0 :=
  contDiffAt_pi.mpr fun y => rotatedTangentSq_smooth (v o) (v y) 2

omit [Fintype Y] in
theorem relativePath_hasDeriv (v : Y → Amb d) (o : Y) :
    HasDerivAt (relativePath v o) (relativeVelocity v o) 0 :=
  hasDerivAt_pi.mpr fun y => rotatedTangentSq_derivative (v o) (v y)

theorem relativePath_derivative (f : (Y → Amb d) → ℝ) (v : Y → Amb d) (o : Y)
    (hf : ContDiffAt ℝ 2 f (relativeField v o)) :
    iteratedDeriv 2 (fun g : ℝ => f (relativePath v o (g^2))) 0 =
      2*fderiv ℝ f (relativeField v o) (relativeVelocity v o) := by
  have hs := relativePath_smooth v o
  have hcomp : ContDiffAt ℝ 2 (f ∘ relativePath v o) 0 :=
    (relativePath_zero v o ▸ hf).comp 0 hs
  change iteratedDeriv 2 ((f ∘ relativePath v o) ∘ (fun g : ℝ => g^2)) 0 = _
  rw [iteratedDeriv_comp_two (by simpa using hcomp) (by fun_prop)]
  have hd' : deriv (f ∘ relativePath v o) 0 =
      fderiv ℝ f (relativeField v o) (relativeVelocity v o) := by
    rw [← relativePath_zero v o] at hf ⊢
    exact ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      (relativePath_hasDeriv v o)).deriv
  norm_num [iteratedDeriv_pow,deriv_pow]
  rw [hd']
  ring

/-- On a small common-chart field the relative field and its derivative
lie in the balls used in the uniform interpolation bound. -/
theorem relative_field_budget (v : Y → Amb d) (o : Y) (hv : ‖v‖ ≤ 1/4) :
    ‖relativeField v o‖ ≤ 1/2 ∧ ‖relativeVelocity v o‖ ≤ 1 := by
  have h (y : Y) : ‖v y‖ ≤ 1/4 := (norm_le_pi_norm v y).trans hv
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro y
    exact (norm_sub_le _ _).trans (by linarith [h y,h o] : ‖v y‖+‖v o‖ ≤ 1/2)
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro y
    change ‖((‖v y‖^2-inner ℝ (v o) (v y))/2) • v o‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hinner : |inner ℝ (v o) (v y)| ≤ ‖v o‖*‖v y‖ := abs_real_inner_le_norm _ _
    have hs : ‖v y‖^2 ≤ 1/16 := by nlinarith [h y,norm_nonneg (v y)]
    have hprod : ‖v o‖*‖v y‖ ≤ 1/16 := by
      nlinarith [mul_le_mul (h o) (h y) (norm_nonneg (v y)) (by norm_num : 0 ≤ (1:ℝ)/4)]
    have habs : |‖v y‖^2-inner ℝ (v o) (v y)| ≤ 1/8 := by
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
    calc
      |‖v y‖^2-inner ℝ (v o) (v y)|/2*‖v o‖ ≤ (1/8/2)*(1/4) := by
        gcongr
        exact h o
      _ ≤ 1 := by norm_num

end SigmaModel.DriftTorusMatch

