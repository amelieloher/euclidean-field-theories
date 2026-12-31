module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import SigmaModel.Proofs.Bg.Sphere.Moments.Signs
public import SigmaModel.Statements.FormCalc.TwoLabels

/-!
# Nonnegative spin moments

`FormCalc.MomentsPositive` formalizes the zero-field argument at L5527. Each power of the
interaction is a nonnegative linear combination of coordinate monomials. The product-sphere
integrals of those monomials are nonnegative by the coordinate sign rule at L6190.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel.FormCalc

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem integrable_productUnif {f : Config ι n → ℝ} (hf : Continuous f) :
    Integrable f (productUnif ι n) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [Fintype ι] in
private def coordinate (q : Config ι n) (z : ι × Fin n) : ℝ := (q z.1 : Amb n) z.2

private noncomputable def spinMonomial (k : ι × Fin n → ℕ) (q : Config ι n) : ℝ :=
  ∏ z, coordinate q z ^ k z

private theorem spinMonomial_eq (k : ι × Fin n → ℕ) (q : Config ι n) :
    spinMonomial k q = ∏ x, ∏ i, (q x : Amb n) i ^ k (x, i) := by
  rw [spinMonomial, ← Finset.univ_product_univ, Finset.prod_product]
  rfl

private theorem integral_spinMonomial_nonneg (k : ι × Fin n → ℕ) :
    0 ≤ ∫ q, spinMonomial k q ∂productUnif ι n := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  simp_rw [spinMonomial_eq]
  rw [productUnif, integral_fintype_prod_eq_prod (fun x (q : Sph n) =>
    ∏ i, (q : Amb n) i ^ k (x, i))]
  exact Finset.prod_nonneg fun x _ => (Bg.SphereMonomialSigns.proof n (fun i => k (x, i))).2.2

private theorem continuous_spinMonomial (k : ι × Fin n → ℕ) :
    Continuous (spinMonomial k) := by
  unfold spinMonomial coordinate
  fun_prop

private theorem spinMonomial_add_single [DecidableEq (ι × Fin n)]
    (k : ι × Fin n → ℕ) (q : Config ι n) (z : ι × Fin n) :
    spinMonomial (k + Pi.single z 1) q = spinMonomial k q * coordinate q z := by
  simp only [spinMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single z]
  · rw [Pi.single_eq_same, pow_one]
  · intro w hw
    rw [Pi.single_eq_of_ne hw, pow_zero]

private noncomputable def interaction (a : ι → ι → ℝ) (q : Config ι n) : ℝ :=
  ∑ z : ι × ι × Fin n, a z.1 z.2.1 *
    (coordinate q (z.1, z.2.2) * coordinate q (z.2.1, z.2.2))

private theorem continuous_interaction (a : ι → ι → ℝ) :
    Continuous (interaction (n := n) a) := by
  unfold interaction coordinate
  fun_prop

private theorem integral_interaction_pow_nonneg (a : ι → ι → ℝ) (ha : ∀ x y, 0 ≤ a x y)
    (m : ℕ) (k : ι × Fin n → ℕ) :
    0 ≤ ∫ q, interaction a q ^ m * spinMonomial k q ∂productUnif ι n := by
  classical
  induction m generalizing k with
  | zero => simpa only [pow_zero, one_mul] using integral_spinMonomial_nonneg k
  | succ m ih =>
    let shifted (z : ι × ι × Fin n) :=
      k + Pi.single (z.1, z.2.2) 1 + Pi.single (z.2.1, z.2.2) 1
    let term (z : ι × ι × Fin n) (q : Config ι n) :=
      a z.1 z.2.1 * (interaction a q ^ m * spinMonomial (shifted z) q)
    have hsum (q : Config ι n) :
        interaction a q ^ (m + 1) * spinMonomial k q = ∑ z, term z q := by
      calc
        _ = interaction a q ^ m *
              (∑ z : ι × ι × Fin n, a z.1 z.2.1 *
                (coordinate q (z.1, z.2.2) * coordinate q (z.2.1, z.2.2))) *
              spinMonomial k q := by rw [pow_succ]; rfl
        _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [term, shifted, spinMonomial_add_single]
          ring
    simp_rw [hsum]
    have hterm (z : ι × ι × Fin n) : Integrable (term z) (productUnif ι n) :=
      integrable_productUnif
        ((((continuous_interaction a).pow m).mul
          (continuous_spinMonomial (shifted z))).const_mul _)
    rw [integral_finsetSum _ fun z _ => hterm z]
    refine Finset.sum_nonneg fun z _ => ?_
    dsimp only [term]
    rw [integral_const_mul]
    exact mul_nonneg (ha z.1 z.2.1) (ih (shifted z))

private noncomputable def expPartial (t : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N, t ^ m / (m.factorial : ℝ)

private theorem abs_expPartial_le (t : ℝ) (N : ℕ) :
    |expPartial t N| ≤ Real.exp |t| := by
  calc
    |expPartial t N| ≤ ∑ m ∈ Finset.range N, |t ^ m / (m.factorial : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = expPartial |t| N := by
      simp only [expPartial, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    _ ≤ Real.exp |t| := Real.sum_le_exp_of_nonneg (abs_nonneg _) _

private theorem tendsto_integral_expPartial {f E : Config ι n → ℝ}
    (hf : Continuous f) (hE : Continuous E) :
    Tendsto (fun N => ∫ q, expPartial (E q) N * f q ∂productUnif ι n) atTop
      (𝓝 (∫ q, Real.exp (E q) * f q ∂productUnif ι n)) := by
  refine tendsto_integral_of_dominated_convergence (fun q => Real.exp |E q| * |f q|) ?_ ?_ ?_ ?_
  · intro N
    exact ((continuous_finsetSum _ fun m _ => (hE.pow m).div_const _).mul hf).aestronglyMeasurable
  · exact integrable_productUnif (hE.abs.rexp.mul hf.abs)
  · intro N
    exact .of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_expPartial_le _ _) (abs_nonneg _)
  · refine .of_forall fun q => ?_
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (E q)).tendsto_sum_nat.mul_const (f q)

private theorem integral_expPartial_nonneg (a : ι → ι → ℝ) (ha : ∀ x y, 0 ≤ a x y)
    (k : ι × Fin n → ℕ) (N : ℕ) :
    0 ≤ ∫ q, expPartial (interaction a q) N * spinMonomial k q ∂productUnif ι n := by
  let term (m : ℕ) (q : Config ι n) :=
    (m.factorial : ℝ)⁻¹ * (interaction a q ^ m * spinMonomial k q)
  have hsum (q : Config ι n) :
      expPartial (interaction a q) N * spinMonomial k q = ∑ m ∈ Finset.range N, term m q := by
    rw [expPartial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [term]
    rw [div_eq_mul_inv, mul_comm (interaction a q ^ m), mul_assoc]
  have hterm (m : ℕ) : Integrable (term m) (productUnif ι n) :=
    integrable_productUnif
      ((((continuous_interaction a).pow m).mul (continuous_spinMonomial k)).const_mul _)
  simp_rw [hsum]
  rw [integral_finsetSum _ fun m _ => hterm m]
  refine Finset.sum_nonneg fun m _ => ?_
  dsimp only [term]
  rw [integral_const_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_interaction_pow_nonneg a ha m k)

private theorem neg_pairPotential_eq_interaction (β : ℝ) (c : ι → ι → ℝ) (q : Config ι n) :
    -pairPotential β c (fun _ => 0) (ambient q) =
      interaction (fun x y => β / 2 * c x y) q := by
  simp only [pairPotential, neg_neg, inner_zero_left, Finset.sum_const_zero, add_zero, interaction,
    Fintype.sum_prod_type, coordinate, ambient, PiLp.inner_apply, Real.inner_apply,
    div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

theorem MomentsPositive.proof : MomentsPositive.Stmt := by
  intro ι _ n β c hβ hc k
  let a (x y : ι) := β / 2 * c x y
  let exponents (z : ι × Fin n) := k z.1 z.2
  have ha (x y : ι) : 0 ≤ a x y := mul_nonneg (div_nonneg hβ (by norm_num)) (hc x y)
  have hE := continuous_interaction (n := n) a
  have hnonneg :
      0 ≤ ∫ q, Real.exp (interaction a q) * spinMonomial exponents q ∂productUnif ι n :=
    ge_of_tendsto (tendsto_integral_expPartial (continuous_spinMonomial exponents) hE)
      (.of_forall (integral_expPartial_nonneg a ha exponents))
  have hmon (q : Config ι n) : (∏ x, ∏ i, (q x : Amb n) i ^ k x i) = spinMonomial exponents q :=
    (spinMonomial_eq exponents q).symm
  have hρ : Measurable (fun q => ENNReal.ofReal (Real.exp (interaction a q))) :=
    hE.rexp.measurable.ennreal_ofReal
  simp_rw [hmon, expLaw, neg_pairPotential_eq_interaction]
  rw [integral_withDensity_eq_integral_toReal_smul hρ (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using hnonneg

end SigmaModel.FormCalc
