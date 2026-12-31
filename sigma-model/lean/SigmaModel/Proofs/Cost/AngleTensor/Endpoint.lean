module

public import SigmaModel.Proofs.Cost.AngleTensor.Projection
public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout

/-!
# The projected endpoint of the truncated prediction
The selector and the normalized mean in L5025–L5032.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace SigmaModel.CostAngleTensor

noncomputable section

private theorem selector_range (r : ℝ) : 0 ≤ selector r ∧ selector r ≤ 1 := by
  unfold selector
  split_ifs <;> try norm_num
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by
    linarith [Real.exp_pos (-1 / (3 / 4 - r))])⟩

/-- A degree-two linear test is a selected multiple of a unit-direction harmonic. -/
theorem linear_selected {n : ℕ} (e : Sph n) (m : Amb n) :
    ∃ (a : ℝ) (v : Sph n), 0 ≤ a ∧ a ≤ 1 ∧
      selector ‖m‖ • harmonic 2 m = a • harmonic 2 (v : Amb n) := by
  by_cases hm : m = 0
  · exact ⟨0, e, by norm_num, by norm_num, by simp [hm, selector]⟩
  have hnorm : 0 < ‖m‖ := norm_pos_iff.mpr hm
  let v : Sph n := ⟨‖m‖⁻¹ • m, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne'])⟩
  refine ⟨selector ‖m‖, v, (selector_range _).1, (selector_range _).2, ?_⟩
  rw [show (v : Amb n) = ‖m‖⁻¹ • m from rfl,
    SpinContraction.harmonic_pos_smul 2 (inv_pos.mpr hnorm)]

private theorem matrix_measurable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (e : Ω → Sph n) (he : Measurable e) (F : Ω → Tensor n 2)
    (hF : StronglyMeasurable F) (c : ℝ) :
    StronglyMeasurable (fun ω => tangentMatrix (e ω) * tensorMatrix (F ω) *
      tangentMatrix (e ω) + (c / n) • tangentMatrix (e ω)) := by
  have hm : Measurable (fun ω => tangentMatrix (e ω)) :=
    (show Continuous (tangentMatrix : Sph n → _) by
      unfold tangentMatrix
      fun_prop).measurable.comp he
  have hT : StronglyMeasurable (fun ω => tensorMatrix (F ω)) :=
    by simpa only [tensorMatrixCLM_apply] using
      (tensorMatrixCLM n).continuous.comp_stronglyMeasurable hF
  simpa only [Pi.add_def, Pi.mul_def, Pi.smul_apply] using
    ((hm.stronglyMeasurable.mul hT).mul hm.stronglyMeasurable).add
      (hm.stronglyMeasurable.const_smul (c / n))

/-- The error of replacing the degree-two test with the selected harmonic
is controlled by its Lp error. The remaining tangent block has quadratic cost. -/
theorem endpoint_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0} (hp : 1 ≤ p) {n : ℕ} (hn : 2 ≤ n) {c C : ℝ} (_hc : 0 < c)
    (hC : 0 ≤ C)
    (hproj : ∀ (e z v : Sph n) (a : ℝ), 0 ≤ a → a ≤ 1 →
      let G := a • harmonic 2 (v : Amb n)
      ‖tangentMatrix e * tensorMatrix G * tangentMatrix e + (c / n) • tangentMatrix e‖ ≤
        C * (‖G - harmonic 2 (e : Amb n)‖ ^ 2 + |inner ℝ G (harmonic 2 (z : Amb n)) - 1|))
    (e z : Ω → Sph n) (he : Measurable e) (hz : Measurable z)
    (F G : Ω → Tensor n 2) (hF : StronglyMeasurable F) (hG : StronglyMeasurable G)
    (hselect : ∀ ω, ∃ (a : ℝ) (v : Sph n), 0 ≤ a ∧ a ≤ 1 ∧
      G ω = a • harmonic 2 (v : Amb n))
    (U V R : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (herror : SpinLpLe μ p (F - G) U)
    (hangle : SpinLpLe μ (2 * p) (fun ω => G ω - harmonic 2 (e ω : Amb n)) V)
    (hrad : SpinLpLe μ p (fun ω => inner ℝ (F ω) (harmonic 2 (z ω : Amb n)) - 1) R) :
    SpinLpLe μ p (fun ω => tangentMatrix (e ω) * tensorMatrix (F ω) *
      tangentMatrix (e ω) + (c / n) • tangentMatrix (e ω))
      (‖tensorMatrixCLM n‖ * U + C * (V ^ 2 + (R + U))) := by
  let E := fun ω => harmonic 2 (z ω : Amb n)
  have hE : StronglyMeasurable E :=
    ((measurable_harmonic 2).comp (measurable_subtype_coe.comp hz)).stronglyMeasurable
  let f := fun ω => inner ℝ (F ω) (E ω) - 1
  let g := fun ω => inner ℝ (G ω) (E ω) - 1
  have hrad' : SpinLpLe μ p g (R + U) := by
    have hdiff : SpinLpLe μ p (g - f) U := by
      apply herror.of_pointwise
      · exact (hG.inner hE |>.sub stronglyMeasurable_const).sub hrad.1
      · intro ω
        change ‖(inner ℝ (G ω) (E ω) - 1) - (inner ℝ (F ω) (E ω) - 1)‖ ≤
          ‖F ω - G ω‖
        rw [sub_sub_sub_cancel_right, ← inner_sub_left, ← norm_neg (F ω - G ω), neg_sub]
        calc
          _ ≤ ‖G ω - F ω‖ * ‖E ω‖ := abs_real_inner_le_norm _ _
          _ = _ := by rw [show ‖E ω‖ = 1 from norm_harmonic_sphere hn _, mul_one]
    have hs := hrad.add hp hdiff hR hU
    have heq : f + (g - f) = g := by abel
    rwa [heq] at hs
  have hsq := hangle.norm_sq hV
  have hbudget := (hsq.add hp hrad'.norm (sq_nonneg _) (by positivity)).smul C
  have hbudget' := (herror.norm.smul ‖tensorMatrixCLM n‖).add hp hbudget
    (by positivity) (by positivity)
  rw [abs_of_nonneg (norm_nonneg (tensorMatrixCLM n)), abs_of_nonneg hC] at hbudget'
  apply hbudget'.of_pointwise
  · exact matrix_measurable e he F hF c
  · intro ω
    obtain ⟨a, v, ha, ha1, heq⟩ := hselect ω
    have hbound := hproj (e ω) (z ω) v a ha ha1
    rw [← heq] at hbound
    have hsplit :
        tangentMatrix (e ω) * tensorMatrix (F ω) * tangentMatrix (e ω) +
            (c / n) • tangentMatrix (e ω) =
          tangentMatrix (e ω) * tensorMatrix (F ω - G ω) * tangentMatrix (e ω) +
          (tangentMatrix (e ω) * tensorMatrix (G ω) * tangentMatrix (e ω) +
            (c / n) • tangentMatrix (e ω)) := by
      rw [map_sub, mul_sub, sub_mul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have ht := (project_bound (e ω) (tensorMatrix (F ω - G ω))).trans
      (norm_tensorMatrix_le (F ω - G ω))
    refine (add_le_add ht hbound).trans_eq ?_
    rw [Real.norm_of_nonneg (by
      change 0 ≤ ‖tensorMatrixCLM n‖ * ‖F ω - G ω‖ + C * (_ + ‖g ω‖)
      positivity)]
    rfl

end

end SigmaModel.CostAngleTensor
