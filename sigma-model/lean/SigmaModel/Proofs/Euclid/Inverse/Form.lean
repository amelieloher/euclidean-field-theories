module

public import SigmaModel.Proofs.Euclid.Inverse.Graph
public import SigmaModel.Proofs.Euclid.Inverse.Hessian
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # Continuous coercive form of the tensor inverse, P2:L2493, L2507. -/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace SigmaModel.EuclidInverse

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}

namespace FormData

variable (D : FormData ι d)

def hessBound : ℝ := max D.hW.2.2.2.choose 0

theorem hess_bound (z : EuclidCoords ι d) (a c : EuclidCoord ι d) :
    |euclidHess D.W z a c| ≤ D.hessBound :=
  (D.hW.2.2.2.choose_spec z a c).trans (le_max_left _ _)

theorem hess_mem (a c : EuclidCoord ι d) :
    MemLp (fun z => euclidHess D.W z a c) ∞ D.law := by
  let : IsProbabilityMeasure D.law :=
    (EuclidNormalize.proof d D.γ D.b D.W D.hb D.hW).2.2.1
  have h := deriv_polynomial (deriv_polynomial D.hW.2.1 a) c
  exact MemLp.of_bound h.1.continuous.aestronglyMeasurable D.hessBound
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using D.hess_bound z a c)

def hessMul (a c : EuclidCoord ι d) : Lp ℝ 2 D.law →L[ℝ] Lp ℝ 2 D.law :=
  lpMultiplier _ (D.hess_mem a c) D.hessBound (le_max_right _ _)
    (Filter.Eventually.of_forall fun z => D.hess_bound z a c)

theorem hessMul_ae (a c : EuclidCoord ι d) (f : Lp ℝ 2 D.law) :
    (D.hessMul a c f : EuclidCoords ι d → ℝ) =ᵐ[D.law]
      fun z => euclidHess D.W z a c * f z :=
  lpMultiplier_ae _ _ _ _ _ _

def gradForm (j : ℕ) : JetSpace D.law j →L[ℝ] JetSpace D.law j →L[ℝ] ℝ :=
  ∑ A, ∑ c, (innerSL ℝ).bilinearComp
    (projection (Sum.inr (A,c))) (projection (Sum.inr (A,c)))

def massForm (j : ℕ) : JetSpace D.law j →L[ℝ] JetSpace D.law j →L[ℝ] ℝ :=
  ∑ A : EuclidIndex ι d j, ∑ k : Fin j, ∑ c,
    (innerSL ℝ).bilinearComp
      ((D.hessMul (A k) c).comp (projection (Sum.inl (Function.update A k c))))
      (projection (Sum.inl A))

def form (j : ℕ) : JetSpace D.law j →L[ℝ] JetSpace D.law j →L[ℝ] ℝ :=
  D.b⁻¹ • D.gradForm j + D.massForm j

theorem gradForm_apply (U V : JetSpace D.law j) :
    D.gradForm j U V = ∫ z, ∑ A, ∑ c, derivative U z A c * derivative V z A c ∂D.law := by
  simp only [gradForm, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    projection_apply, innerSL_apply_apply, L2.inner_def, Real.inner_apply]
  rw [integral_finsetSum]
  · apply sum_congr rfl fun A _ => ?_
    rw [integral_finsetSum]
    · rfl
    · intro c _
      exact (Lp.memLp (U.ofLp (Sum.inr (A,c)))).integrable_mul
        (Lp.memLp (V.ofLp (Sum.inr (A,c))))
  · intro A _
    exact integrable_finsetSum _ fun c _ =>
      (Lp.memLp (U.ofLp (Sum.inr (A,c)))).integrable_mul
        (Lp.memLp (V.ofLp (Sum.inr (A,c))))

theorem massTerm_integrable (U V : JetSpace D.law j) (A : EuclidIndex ι d j)
    (k : Fin j) (c : EuclidCoord ι d) :
    Integrable (fun z => euclidHess D.W z (A k) c *
      value U z (Function.update A k c) * value V z A) D.law := by
  have h := (Lp.memLp (D.hessMul (A k) c (U.ofLp (Sum.inl (Function.update A k c))))).integrable_mul
    (Lp.memLp (V.ofLp (Sum.inl A)))
  refine h.congr ?_
  filter_upwards [D.hessMul_ae (A k) c (U.ofLp (Sum.inl (Function.update A k c)))]
    with z hz
  simp only [Pi.mul_apply, hz, value]

theorem massForm_apply (U V : JetSpace D.law j) :
    D.massForm j U V = ∫ z, ∑ A, euclidMass D.W z (value U z) A * value V z A ∂D.law := by
  simp only [massForm, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, projection_apply, innerSL_apply_apply, L2.inner_def,
    Real.inner_apply, euclidMass, sum_mul]
  rw [integral_finsetSum]
  · apply sum_congr rfl fun A _ => ?_
    rw [integral_finsetSum]
    · apply sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum]
      · apply sum_congr rfl fun c _ => ?_
        apply integral_congr_ae
        filter_upwards [D.hessMul_ae (A k) c (U.ofLp (Sum.inl (Function.update A k c)))]
          with z hz
        simp only [hz, value]
      · exact fun c _ => D.massTerm_integrable U V A k c
    · exact fun k _ => integrable_finsetSum _ fun c _ => D.massTerm_integrable U V A k c
  · exact fun A _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun c _ => D.massTerm_integrable U V A k c

theorem form_apply (U V : JetSpace D.law j) :
    D.form j U V =
      ∫ z, D.b⁻¹ * (∑ A, ∑ c, derivative U z A c * derivative V z A c) +
        ∑ A, euclidMass D.W z (value U z) A * value V z A ∂D.law := by
  simp only [form, add_apply, smul_apply, smul_eq_mul,
    gradForm_apply, massForm_apply]
  rw [integral_add, integral_const_mul]
  · exact (integrable_finsetSum _ fun A _ => integrable_finsetSum _ fun c _ =>
      (Lp.memLp (U.ofLp (Sum.inr (A,c)))).integrable_mul
        (Lp.memLp (V.ofLp (Sum.inr (A,c))))).const_mul D.b⁻¹
  · simp only [euclidMass, sum_mul]
    exact integrable_finsetSum _ fun A _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun c _ => D.massTerm_integrable U V A k c

def valueNormSq (U : JetSpace D.law j) : ℝ :=
  ∑ A, ‖U.ofLp (Sum.inl A)‖ ^ 2

theorem valueNormSq_eq (U : JetSpace D.law j) :
    D.valueNormSq U = ∫ z, ∑ A, value U z A ^ 2 ∂D.law := by
  unfold valueNormSq
  rw [integral_finsetSum]
  · apply sum_congr rfl fun A _ => ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [value, pow_two]
  · intro A _
    simp_rw [pow_two]
    exact (Lp.memLp (U.ofLp (Sum.inl A))).integrable_mul
      (Lp.memLp (U.ofLp (Sum.inl A)))

theorem gradForm_self (U : JetSpace D.law j) :
    D.gradForm j U U = ∑ A, ∑ c, ‖U.ofLp (Sum.inr (A,c))‖ ^ 2 := by
  simp [gradForm, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    projection_apply, innerSL_apply_apply]

theorem form_norm_sq (U : JetSpace D.law j) :
    ‖U‖ ^ 2 = D.valueNormSq U + D.gradForm j U U := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_prod_type,
    D.gradForm_self, valueNormSq]

theorem mass_lower (U : JetSpace D.law j) :
    j * D.γ * D.valueNormSq U ≤ D.massForm j U U := by
  rw [D.massForm_apply, D.valueNormSq_eq, ← integral_const_mul]
  apply integral_mono
  · exact (integrable_finsetSum _ fun A _ => by
      simp_rw [pow_two]
      exact (Lp.memLp (U.ofLp (Sum.inl A))).integrable_mul
        (Lp.memLp (U.ofLp (Sum.inl A)))).const_mul _
  · simp only [euclidMass, sum_mul]
    exact integrable_finsetSum _ fun A _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun c _ => D.massTerm_integrable U U A k c
  · exact fun z => mass_coercive D.hW z (value U z)

theorem gradForm_nonneg (U : JetSpace D.law j) : 0 ≤ D.gradForm j U U := by
  rw [D.gradForm_self]
  positivity

theorem valueNormSq_nonneg (U : JetSpace D.law j) : 0 ≤ D.valueNormSq U := by
  unfold valueNormSq
  positivity

theorem form_lower (U : JetSpace D.law j) :
    j * D.γ * D.valueNormSq U + D.b⁻¹ * D.gradForm j U U ≤ D.form j U U := by
  have h := D.mass_lower U
  simp only [form, add_apply, smul_apply, smul_eq_mul]
  linarith

theorem form_coercive (hj : 0 < j) : IsCoercive (D.form j) := by
  let c := min (j * D.γ) D.b⁻¹
  have hγ := D.hW.1
  have hb := D.hb
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, fun U => ?_⟩
  rw [mul_assoc, ← pow_two, D.form_norm_sq, mul_add]
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (j * D.γ) D.b⁻¹)
    (D.valueNormSq_nonneg U)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (j * D.γ) D.b⁻¹)
    (D.gradForm_nonneg U)
  exact (add_le_add h1 h2).trans (D.form_lower U)

def load (f : EuclidCoords ι d → EuclidTensor ι d j)
    (hf : ∀ A, MemLp (fun z => f z A) 2 D.law) : JetSpace D.law j →L[ℝ] ℝ :=
  ∑ A, (innerSL ℝ ((hf A).toLp _)).comp (projection (Sum.inl A))

theorem load_apply (f : EuclidCoords ι d → EuclidTensor ι d j)
    (hf : ∀ A, MemLp (fun z => f z A) 2 D.law) (U : JetSpace D.law j) :
    D.load f hf U = ∫ z, ∑ A, f z A * value U z A ∂D.law := by
  simp only [load, _root_.sum_apply, ContinuousLinearMap.comp_apply, projection_apply,
    innerSL_apply_apply, L2.inner_def, Real.inner_apply]
  rw [integral_finsetSum]
  · apply sum_congr rfl fun A _ => ?_
    apply integral_congr_ae
    filter_upwards [(hf A).coeFn_toLp] with z hz
    rw [hz]
    rfl
  · exact fun A _ => (hf A).integrable_mul (Lp.memLp (U.ofLp (Sum.inl A)))

end FormData
end
end SigmaModel.EuclidInverse



