module

public import SigmaModel.Proofs.Exp.ResidualTerms.ScalarBound
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The scalar resolvent integrals on all matrix entries (L1600, L1616–L1619)

The finite-window inverse is measurable in the resolvent parameter. The extra
covariance factor provides an integrable majorant even off the diagonal.
-/

public section

namespace SigmaModel.ResidualWalks

open MeasureTheory
open scoped Matrix

variable {G : Type} [DecidableEq G]

theorem windowInv_measurable (A d : G → G → ℝ) (E : Finset G) (r : ℝ) (x y : G) :
    Measurable (fun v => windowInv A d E r v x y) := by
  let S := window d E r y
  by_cases h : x ∈ S ∧ y ∈ S
  · let i : S := ⟨x, h.1⟩
    let j : S := ⟨y, h.2⟩
    let M (v : ℝ) : Matrix S S ℝ := Matrix.of fun a b => A a b + if a = b then v else 0
    have hM : M = fun v => (Matrix.of fun a b : S => A a b) + v • (1 : Matrix S S ℝ) := by
      funext v
      ext a b
      by_cases he : a = b <;> simp [M, he]
    have hm : Continuous M := by rw [hM]; fun_prop
    change Measurable (fun v => if h' : x ∈ S ∧ y ∈ S then
      (M v)⁻¹ ⟨x, h'.1⟩ ⟨y, h'.2⟩ else 0)
    simp only [h, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hm.matrix_det.measurable.inv.mul
      (hm.matrix_adjugate.measurable.eval_matrix (i := i) (j := j))
  · have he (v : ℝ) : windowInv A d E r v x y = 0 := by
      unfold windowInv
      exact dite_eq_right h
    simp_rw [he]
    exact measurable_const

theorem windowCov_measurable (A d : G → G → ℝ) (E : Finset G) (r : ℝ) (x y : G) :
    Measurable (fun v => windowCov A d E r v x y) :=
  ((windowInv_measurable A d E r x y).add (windowInv_measurable A d E r y x)).div_const _

theorem windowDefect_measurable (A d : G → G → ℝ) (E : Finset G) (r : ℝ) (x y : G) :
    Measurable (fun v => windowDefect A d E r v x y) := by
  classical
  by_cases h : x ∈ E ∧ y ∈ E
  · simp only [windowDefect, h]
    refine (Finset.measurable_sum _ fun z _ => ?_).sub measurable_const
    exact (show Measurable (fun v : ℝ => A x z + if x = z then v else 0) by
      by_cases he : x = z
      · subst x
        simp only [ite_true]
        exact measurable_const.add measurable_id
      · simp [he]).mul (windowCov_measurable A d E r z y)
  · simp [windowDefect, h]

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem scalar1_integrable (q e B : ℝ) (hq : 1 ≤ q) (he : 0 ≤ e) (hB : 0 ≤ B)
    (C U : ℝ → Finset I → Matrix J J ℝ)
    (hC : ∀ v ≥ 0, RowBound q (C v) (B / (1 + v)))
    (hU : ∀ v ≥ 0, RowBound q (U v) (e / (1 + v)))
    (hmC : ∀ R, Measurable (fun v => C v R)) (hmU : ∀ R, Measurable (fun v => U v R))
    (k : ℕ) (R : Finset I) (i j : J) :
    IntegrableOn (fun v => (C v R * (-U v R) ^ (k + 1)) i j) (Set.Ioi 0) := by
  let b (v : ℝ) := B * e ^ (k + 1) * (1 + v ^ 2)⁻¹
  have hb : IntegrableOn b (Set.Ioi 0) := integrable_inv_one_add_sq.integrableOn.const_mul _
  have hm : Measurable (fun v => (C v R * (-U v R) ^ (k + 1)) i j) := by
    have hp : Measurable (fun v => (-U v R) ^ (k + 1)) :=
      (continuous_pow _).measurable.comp (continuous_neg.measurable.comp (hmU R))
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => (hmC R).eval_matrix.mul hp.eval_matrix
  apply hb.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
    with v hv
  have hv' : 0 < v := hv
  have hrow := (hC v hv.le).mul hq ((hU v hv.le).neg.pow hq (k + 1))
  have hentry : |(C v R * (-U v R) ^ (k + 1)) i j| ≤
      (B / (1 + v)) * (e / (1 + v)) ^ (k + 1) := by
    refine (abs_evaluation_le_mass q hq (fun R => (C v R * (-U v R) ^ (k + 1)) i j) R).trans ?_
    exact (Finset.single_le_sum
      (f := fun l => mass q (fun R => (C v R * (-U v R) ^ (k + 1)) i l))
      (fun l _ => mass_nonneg q (zero_le_one.trans hq) _) (Finset.mem_univ j)).trans (hrow i)
  rw [Real.norm_eq_abs]
  refine hentry.trans ?_
  unfold b
  rw [div_pow, div_mul_div_comm, ← pow_succ', div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  calc
    1 + v ^ 2 ≤ (1 + v) ^ 2 := by nlinarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + v) (by omega)

end SigmaModel.ResidualWalks
