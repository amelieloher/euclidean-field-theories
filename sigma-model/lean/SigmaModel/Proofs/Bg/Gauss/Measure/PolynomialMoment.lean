module

public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# GaussianPolynomialMoment

Polynomial Gaussian domination at L1514 and L3967. The scalar bound is
rescaled from a standard normal, and Jensen's inequality handles the coordinate sum.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.Bg

private theorem standard_polynomial_integrable (r : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ r) (gaussianReal 0 1) := by
  by_cases hr : r = 0
  · simp [hr]
  have h₀ := IsGaussian.memLp_id (gaussianReal 0 1) (r : ℝ≥0∞) (ENNReal.natCast_ne_top r)
  have h₁ : MemLp (fun _ : ℝ => (1 : ℝ)) (r : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_const 1
  have h : Integrable (fun x : ℝ => ‖1 + ‖x‖‖ ^ r) (gaussianReal 0 1) :=
    (h₁.add h₀.norm).integrable_norm_pow hr
  have hpos (x : ℝ) : 0 ≤ 1 + ‖x‖ := by positivity
  convert h using 1
  funext x
  rw [Real.norm_of_nonneg (hpos x), Real.norm_eq_abs]

private theorem scalar_polynomial (r : ℕ) (v : ℝ≥0) {K : ℝ} (hv : (v : ℝ) ≤ K) :
    let f := fun x : ℝ => (1 + |x|) ^ r
    Integrable f (gaussianReal 0 v) ∧
      (∫ x, f x ∂gaussianReal 0 v) ≤
        (1 + Real.sqrt K) ^ r * ∫ x, f x ∂gaussianReal 0 1 := by
  intro f
  let s := Real.sqrt (v : ℝ)
  have hm : MeasurePreserving (fun x : ℝ => s * x) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hb (x : ℝ) : f (s * x) ≤ (1 + Real.sqrt K) ^ r * f x := by
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hsK := Real.sqrt_le_sqrt hv
    change (1 + |s * x|) ^ r ≤ (1 + Real.sqrt K) ^ r * (1 + |x|) ^ r
    rw [← mul_pow, abs_mul, abs_of_nonneg hs]
    have hx : s * |x| ≤ Real.sqrt K * |x| := mul_le_mul_of_nonneg_right hsK (abs_nonneg x)
    have h : 1 + s * |x| ≤ (1 + Real.sqrt K) * (1 + |x|) := by
      nlinarith [Real.sqrt_nonneg K, abs_nonneg x]
    exact pow_le_pow_left₀ (by positivity) h _
  have hi := (standard_polynomial_integrable r).const_mul ((1 + Real.sqrt K) ^ r)
  have hi' : Integrable (fun x => f (s * x)) (gaussianReal 0 1) :=
    hi.mono' (hf.measurable.comp hm.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]
        exact hb x)
  refine ⟨(hm.integrable_comp hf.aestronglyMeasurable).mp hi', ?_⟩
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable,
    ← integral_const_mul]
  exact integral_mono hi' hi hb

private theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i, |x i| := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  have h := norm_sum_le Finset.univ (fun i => ⟪b i, x⟫ • b i)
  rw [b.sum_repr' x] at h
  simpa only [norm_smul, b, EuclideanSpace.basisFun_inner, Real.norm_eq_abs,
    (EuclideanSpace.basisFun ι ℝ).orthonormal.norm_eq_one, mul_one] using h

theorem GaussianPolynomialMoment.proof : GaussianPolynomialMoment.Stmt := by
  intro r
  let C := 1 + ∫ x : ℝ, (1 + |x|) ^ r ∂gaussianReal 0 1
  have hC : 1 ≤ C := by
    exact le_add_of_nonneg_right (integral_nonneg fun _ => by positivity)
  refine ⟨C, by linarith, ?_⟩
  intro ι _ _ S K hS hK hdiag f ν
  classical
  let d : ℝ := 1 + (Fintype.card ι : ℝ)
  let B := C * (1 + Real.sqrt K) ^ r
  have hd : 0 < d := by dsimp [d]; positivity
  let g (i : Option ι) (x : EuclideanSpace ℝ ι) : ℝ :=
    i.elim 1 (fun i => 1 + |x i|)
  have hg (i : Option ι) (x : EuclideanSpace ℝ ι) : 0 ≤ g i x := by
    cases i <;> simp only [g, Option.elim_none, Option.elim_some] <;> positivity
  have hgi (i : Option ι) :
      Integrable (fun x => g i x ^ r) ν ∧ (∫ x, g i x ^ r ∂ν) ≤ B := by
    cases i with
    | none =>
      simp only [g, Option.elim_none, one_pow]
      refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      have hbase : 1 ≤ 1 + Real.sqrt K := le_add_of_nonneg_right (Real.sqrt_nonneg K)
      exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hbase)
    | some i =>
      have h := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
      have hf : Continuous (fun x : ℝ => (1 + |x|) ^ r) := by fun_prop
      have hi := scalar_polynomial r (S i i).toNNReal
        (by simpa only [Real.coe_toNNReal _ (hS.diag_nonneg)] using hdiag i)
      simp only [g, Option.elim_some]
      refine ⟨(h.integrable_comp hf.aestronglyMeasurable).mpr hi.1, ?_⟩
      have he := integral_map (μ := ν) h.measurable.aemeasurable hf.aestronglyMeasurable
      change (∫ x, (1 + |x|) ^ r ∂ν.map (fun x => x i)) = _ at he
      rw [h.map_eq] at he
      rw [← he]
      refine hi.2.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  have hw : ∑ _ : Option ι, d⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_option, Nat.cast_add,
      Nat.cast_one]
    change ((Fintype.card ι : ℝ) + 1) * d⁻¹ = 1
    rw [add_comm, show 1 + (Fintype.card ι : ℝ) = d from rfl, mul_inv_cancel₀ hd.ne']
  have hpt (x : EuclideanSpace ℝ ι) : f x ≤ d ^ r * ∑ i, d⁻¹ * g i x ^ r := by
    have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
      (fun _ : Option ι => d⁻¹) (fun i => g i x)
      (fun _ _ => inv_nonneg.mpr hd.le) hw (fun i _ => hg i x) r
    have hsum : 1 + ‖x‖ ≤ ∑ i, g i x := by
      rw [Fintype.sum_option]
      simp only [g, Option.elim_none, Option.elim_some]
      exact add_le_add_right ((norm_le_sum_abs x).trans
        (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left zero_le_one)) 1
    have hle := mul_le_mul_of_nonneg_left hj (pow_nonneg hd.le r)
    rw [← mul_pow, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at hle
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖x‖) hsum r).trans hle
  have hi : Integrable (fun x => d ^ r * ∑ i, d⁻¹ * g i x ^ r) ν :=
    (integrable_finsetSum _ fun i _ => (hgi i).1.const_mul d⁻¹).const_mul _
  have hf : Integrable f ν := hi.mono' (by dsimp [f]; fun_prop)
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]
      exact hpt x)
  refine ⟨hf, (integral_mono hf hi hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hgi i).1.const_mul d⁻¹)]
  simp_rw [integral_const_mul]
  calc
    d ^ r * ∑ i, d⁻¹ * (∫ x, g i x ^ r ∂ν) ≤ d ^ r * ∑ _ : Option ι, d⁻¹ * B := by
      gcongr with i _
      exact (hgi i).2
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]; dsimp [B, d]; ring

end SigmaModel.Bg
