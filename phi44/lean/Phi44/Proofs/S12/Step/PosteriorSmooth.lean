module

public import Phi44.Defs.S12.Setup
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Tilted

/-! Differentiability of a Gaussian observation of integrable data.
The derivative of the likelihood in the observed field is bounded. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Matrix

namespace Phi44.Proofs.S12Step

variable {X Y E : Type*} [MeasurableSpace X] [Fintype Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weighted_mean_hasFDerivAt {μ : Measure X} {A : X → Y → ℝ}
    (hA : Measurable A) {F : X → E} (hF : Integrable F μ) (y : Y → ℝ) :
    let Q (x : X) (z : Y → ℝ) := -(1 / 2 : ℝ) * ∑ i, (A x i - z i) ^ 2
    let D (x : X) (z : Y → ℝ) : (Y → ℝ) →L[ℝ] ℝ :=
      ∑ i, (A x i - z i) • ContinuousLinearMap.proj i
    HasFDerivAt (fun z => ∫ x, Real.exp (Q x z) • F x ∂μ)
      (∫ x, (D x y).smulRight (Real.exp (Q x y) • F x) ∂μ) y ∧
    Integrable (fun x => (D x y).smulRight (Real.exp (Q x y) • F x)) μ := by
  intro Q D
  classical
  let L (i : Y) : (Y → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let T (y : Y → ℝ) (x : X) := Real.exp (Q x y) • F x
  let T' (y : Y → ℝ) (x : X) := (D x y).smulRight (T y x)
  have hD (x : X) (y : Y → ℝ) : HasFDerivAt (Q x) (D x y) y := by
    have h (i : Y) :
        HasFDerivAt (fun z : Y → ℝ => (A x i - z i) ^ 2)
          ((2 * (A x i - y i)) • (-(L i))) y :=
      ((L i).hasFDerivAt.const_sub (A x i)).pow 2 |>.congr_fderiv (by simp [L])
    convert (HasFDerivAt.sum (u := Finset.univ) fun i _ => h i).const_mul (-(1 / 2 : ℝ)) using 1
    · funext z
      simp only [Q, Finset.sum_apply]
    · ext z
      simp only [D, _root_.sum_apply, _root_.smul_apply, _root_.neg_apply,
        ContinuousLinearMap.proj_apply, L, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hq (x : X) (y : Y → ℝ) : Q x y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hm (y : Y → ℝ) : AEStronglyMeasurable (T y) μ := by
    have hc : Continuous (fun z : Y → ℝ => Real.exp (-(1 / 2) * ∑ i, (z i - y i) ^ 2)) := by fun_prop
    exact (hc.measurable.comp hA).aestronglyMeasurable.smul hF.aestronglyMeasurable
  have hm' (y : Y → ℝ) : AEStronglyMeasurable (T' y) μ := by
    have hc : Continuous (fun z : Y → ℝ => ∑ i, (z i - y i) • L i) := by fun_prop
    have hs : Continuous (fun p : (((Y → ℝ) →L[ℝ] ℝ) × E) => p.1.smulRight p.2) :=
      ((ContinuousLinearMap.smulRightL ℝ (Y → ℝ) E).continuous.comp continuous_fst).clm_apply continuous_snd
    exact hs.comp_aestronglyMeasurable (((hc.measurable.comp hA).aestronglyMeasurable).prodMk (hm y))
  have hi (y : Y → ℝ) : Integrable (T y) μ := by
    refine hF.norm.mono' (hm y) (ae_of_all _ fun x => ?_)
    rw [show T y x = Real.exp (Q x y) • F x by rfl, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (hq x y))
  let C := ∑ i : Y, ‖L i‖
  have hb (x : X) (y : Y → ℝ) : ‖T' y x‖ ≤ C * ‖F x‖ := by
    have hx (i : Y) : |A x i - y i| * Real.exp (Q x y) ≤ 1 := by
      let r := A x i - y i
      have hh : |r| ≤ Real.exp (-Q x y) := by
        have h₁ : r ^ 2 ≤ ∑ j, (A x j - y j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (A x j - y j)) (Finset.mem_univ i)
        have h₂ : |r| ≤ 1 + r ^ 2 / 2 := by nlinarith only [sq_abs r, sq_nonneg (|r| - 1)]
        have he : r ^ 2 / 2 ≤ -Q x y := by dsimp only [Q]; linarith only [h₁]
        exact h₂.trans ((by simpa only [add_comm] using Real.add_one_le_exp (r ^ 2 / 2) :
          1 + r ^ 2 / 2 ≤ Real.exp (r ^ 2 / 2)).trans (Real.exp_le_exp.mpr he))
      exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    rw [show T' y x = (D x y).smulRight (Real.exp (Q x y) • F x) by rfl,
      ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hx i)
  have hd (z : Y → ℝ) (x : X) : HasFDerivAt (fun t => T t x) (T' z x) z := by
    convert ((hD x z).exp.smul_const (F x)) using 1
    ext v
    simp only [T', T, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_smul,
      smul_eq_mul]
    congr 1
    ring
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (Filter.univ_mem : Set.univ ∈ 𝓝 y)
    (Eventually.of_forall hm) (hi y) (hm' y) (ae_of_all _ fun x z _ => hb x z)
    (hF.norm.const_mul C) (ae_of_all _ fun x z _ => hd z x), ?_⟩
  exact (hF.norm.const_mul C).mono' (hm' y) (ae_of_all _ fun x => hb x y)

/-- The conditional expectation under one block observation is differentiable
on integrable data of the preceding Gibbs law. -/
theorem conditional_mean_differentiable {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hH : HasGibbsDensity H)
    {F : TorusField (b * N) → ℂ} (hF : Integrable F (gibbsLaw H)) :
    Differentiable ℝ (fun y : TorusField N => ∫ x, F x ∂conditionalLaw b H y) ∧
    ∀ y i,
      classicalGrad (fun z : TorusField N => ∫ x, F x ∂conditionalLaw b H z) y i =
        (∫ x, ((blockAvg b N *ᵥ x) i - y i) • F x ∂conditionalLaw b H y) -
          (∫ x, ((blockAvg b N *ᵥ x) i - y i) ∂conditionalLaw b H y) •
            (∫ x, F x ∂conditionalLaw b H y) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hH.isProbabilityMeasure
  let A (x : TorusField (b * N)) := blockAvg b N *ᵥ x
  have hA : Measurable A := by
    dsimp only [A, Matrix.mulVec, dotProduct]
    fun_prop
  let q (y : TorusField N) (x : TorusField (b * N)) :=
    -(1 / 2 : ℝ) * ∑ i, (A x i - y i) ^ 2
  let Z (y : TorusField N) := ∫ x, Real.exp (q y x) ∂μ
  let P (y : TorusField N) := ∫ x, Real.exp (q y x) • F x ∂μ
  have hP : Differentiable ℝ P := fun y => (weighted_mean_hasFDerivAt hA hF y).1.differentiableAt
  have hZ : Differentiable ℝ Z := by
    have hh : Differentiable ℝ (fun y : TorusField N => ∫ x, Real.exp (q y x) • (1 : ℝ) ∂μ) :=
      fun y => (weighted_mean_hasFDerivAt hA (integrable_const (μ := μ) (1 : ℝ)) y).1.differentiableAt
    simpa only [smul_eq_mul, mul_one, Z, q] using hh
  have hz (y : TorusField N) : 0 < Z y := by
    have hq : Measurable (q y) := by
      exact (show Continuous (fun z : TorusField N => -(1 / 2 : ℝ) * ∑ i, (z i - y i) ^ 2) by
        fun_prop).measurable.comp hA
    have hi : Integrable (fun x => Real.exp (q y x)) μ := by
      refine (integrable_const (μ := μ) (1 : ℝ)).mono' hq.exp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact integral_exp_pos hi
  have he (y : TorusField N) : conditionalLaw b H y = μ.tilted (q y) := by
    change (volume : Measure (TorusField (b * N))).tilted (fun x => -conditionalPotential b H y x) =
      ((volume : Measure (TorusField (b * N))).tilted (fun x => -H x)).tilted (q y)
    rw [tilted_tilted hH.1]
    congr 1
    funext x
    simp only [conditionalPotential, A, q, Pi.add_apply]
    ring
  have hh : (fun y : TorusField N => ∫ x, F x ∂conditionalLaw b H y) =
      fun y => (Z y)⁻¹ • P y := by
    funext y
    rw [he y, integral_tilted, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_smul]
    congr 1
    exact (div_eq_inv_mul _ _)
  refine ⟨hh.symm ▸ (hZ.inv fun y => (hz y).ne').smul hP, fun y i => ?_⟩
  let D (x : TorusField (b * N)) : TorusField N →L[ℝ] ℝ :=
    ∑ i, (A x i - y i) • ContinuousLinearMap.proj i
  let P' := ∫ x, (D x).smulRight (Real.exp (q y x) • F x) ∂μ
  let Z' := ∫ x, (D x).smulRight (Real.exp (q y x) • (1 : ℝ)) ∂μ
  have hp := weighted_mean_hasFDerivAt hA hF y
  have hz' := weighted_mean_hasFDerivAt hA (integrable_const (μ := μ) (1 : ℝ)) y
  have hpD : HasFDerivAt P P' y := hp.1
  have hzD : HasFDerivAt Z Z' y := by
    simpa only [Z, Z', q, D, smul_eq_mul, mul_one] using hz'.1
  have hD' := ((hasFDerivAt_inv (hz y).ne').comp y hzD).smul hpD
  have ha (x : TorusField (b * N)) : D x (Pi.single i 1) = A x i - y i := by
    classical
    simp [D, Pi.single_apply]
  have hiP : P' (Pi.single i 1) = ∫ x, Real.exp (q y x) • ((A x i - y i) • F x) ∂μ := by
    rw [ContinuousLinearMap.integral_apply hp.2]
    apply integral_congr_ae
    filter_upwards with x
    change D x (Pi.single i 1) • (Real.exp (q y x) • F x) = _
    rw [ha, smul_comm]
  have hiZ : Z' (Pi.single i 1) = ∫ x, Real.exp (q y x) * (A x i - y i) ∂μ := by
    rw [ContinuousLinearMap.integral_apply hz'.2]
    apply integral_congr_ae
    filter_upwards with x
    change D x (Pi.single i 1) * (Real.exp (q y x) * 1) = _
    rw [ha, mul_one, mul_comm]
  have hn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : TorusField (b * N) → E) :
      ∫ x, G x ∂conditionalLaw b H y = (Z y)⁻¹ • (∫ x, Real.exp (q y x) • G x ∂μ) := by
    rw [he y, integral_tilted, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_smul]
    congr 1
    exact div_eq_inv_mul _ _
  unfold classicalGrad partialAt
  rw [hh]
  change fderiv ℝ (((fun x : ℝ => x⁻¹) ∘ Z) • P) y (Pi.single i 1) = _
  rw [hD'.fderiv]
  change _ = (∫ x, (A x i - y i) • F x ∂conditionalLaw b H y) -
    (∫ x, A x i - y i ∂conditionalLaw b H y) • (∫ x, F x ∂conditionalLaw b H y)
  have hpval : (∫ x, (A x i - y i) • F x ∂conditionalLaw b H y) =
      (Z y)⁻¹ • P' (Pi.single i 1) :=
    (hn (fun x => (A x i - y i) • F x)).trans (congrArg ((Z y)⁻¹ • ·) hiP.symm)
  have hzval : (∫ x, A x i - y i ∂conditionalLaw b H y) =
      (Z y)⁻¹ * Z' (Pi.single i 1) :=
    (hn (fun x => A x i - y i)).trans (congrArg ((Z y)⁻¹ * ·) hiZ.symm)
  have hfval : (∫ x, F x ∂conditionalLaw b H y) = (Z y)⁻¹ • P y := hn F
  rw [hpval, hzval, hfval]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply,
    smul_smul, smul_eq_mul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

end Phi44.Proofs.S12Step
