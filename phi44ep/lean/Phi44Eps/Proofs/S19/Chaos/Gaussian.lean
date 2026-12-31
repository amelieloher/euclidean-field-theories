module

public import Phi44Eps.Defs.S9.Chain
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.LogLaplace.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S6.TwoCurrents.Cumulant
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The second moment of a polynomial of degree two in a Gaussian field

Paper `paper/phi44eps.tex`, lines 8449–8466. For the centred Gaussian law with the covariance `C` the linear part `∑ L(z) q(z)` and the Wick ordered quadratic part `∑ K(z,w) (q(z)q(w) - C(z,w))` are orthogonal,
and Wick's formula for four factors gives the second moment of each.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Phi44Eps.Proofs.Chaos

variable {X : Type} [Fintype X] [DecidableEq X] {C : Matrix X X ℝ}

/-! ### Moments -/

private theorem integrable_poly (C : Matrix X X ℝ) (n : ℕ) (x : Fin n → X) : Integrable (fun q : X → ℝ => ∏ i, q (x i)) (centredGaussian C) := by
  refine ((GaussianParts.integrable_exp_norm C n).const_mul 1).mono' (by fun_prop : Measurable fun q : X → ℝ => ∏ i, q (x i)).aestronglyMeasurable (.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod, one_mul, Real.exp_nat_mul]
  calc ∏ i, |q (x i)| ≤ ∏ _i : Fin n, Real.exp ‖q‖ := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (norm_le_pi_norm q (x i)).trans (by linarith [Real.add_one_le_exp ‖q‖])
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

theorem isProbabilityMeasure_gauss (C : Matrix X X ℝ) : IsProbabilityMeasure (centredGaussian C) := GaussianParts.instIsProbabilityMeasureCentredGaussian C

theorem integrable_one (C : Matrix X X ℝ) (x : X) : Integrable (fun q : X → ℝ => q x) (centredGaussian C) := by
  simpa using integrable_poly C 1 ![x]

theorem integrable_two (C : Matrix X X ℝ) (x y : X) : Integrable (fun q : X → ℝ => q x * q y) (centredGaussian C) := by
  simpa [Fin.prod_univ_two] using integrable_poly C 2 ![x, y]

private theorem integrable_three (C : Matrix X X ℝ) (x y z : X) : Integrable (fun q : X → ℝ => q x * (q y * q z)) (centredGaussian C) := by
  simpa [Fin.prod_univ_three, mul_assoc] using integrable_poly C 3 ![x, y, z]

private theorem integrable_four (C : Matrix X X ℝ) (x y z w : X) : Integrable (fun q : X → ℝ => q x * q y * (q z * q w)) (centredGaussian C) := by
  simpa [Fin.prod_univ_four, mul_assoc] using integrable_poly C 4 ![x, y, z, w]

/-- The law is symmetric. -/
private theorem map_neg_eq (C : Matrix X X ℝ) : (centredGaussian C).map (fun q => -q) = centredGaussian C := by
  have h1 : (stdGaussian (EuclideanSpace ℝ X)).map (fun x => (-1 : ℝ) • x) = stdGaussian (EuclideanSpace ℝ X) := by
    have : IsFiniteMeasure ((stdGaussian (EuclideanSpace ℝ X)).map (fun x => (-1 : ℝ) • x)) := inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_map_smul, charFun_stdGaussian, charFun_stdGaussian, norm_smul]
    simp
  rw [centredGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← h1, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f : EuclideanSpace ℝ X → X → ℝ => (stdGaussian (EuclideanSpace ℝ X)).map f) (funext fun x => ?_)
  simp

private theorem integral_odd {f : (X → ℝ) → ℝ} (hf : Measurable f) (h : ∀ q, f (-q) = -f q) : ∫ q, f q ∂centredGaussian C = 0 := by
  have h1 : ∫ q, f q ∂centredGaussian C = ∫ q, f (-q) ∂centredGaussian C := by
    conv_lhs => rw [← map_neg_eq C]
    exact integral_map (μ := centredGaussian C) (φ := fun q : X → ℝ => -q) (by fun_prop : Measurable fun q : X → ℝ => -q).aemeasurable hf.aestronglyMeasurable
  simp only [h, integral_neg] at h1
  linarith

theorem integral_one (C : Matrix X X ℝ) (x : X) : ∫ q, q x ∂centredGaussian C = 0 := integral_odd (f := fun q : X → ℝ => q x) (measurable_pi_apply x) fun _ => rfl

private theorem integral_three (C : Matrix X X ℝ) (x y z : X) : ∫ q, q x * (q y * q z) ∂centredGaussian C = 0 :=
  integral_odd (f := fun q : X → ℝ => q x * (q y * q z)) (by fun_prop) fun q => by simp only [Pi.neg_apply]; ring

theorem integral_two (hC : C.PosSemidef) (x y : X) : ∫ q, q x * q y ∂centredGaussian C = C x y := by
  have hL (z : X) : MemLp (fun q : X → ℝ => q z) 2 (centredGaussian C) :=
    (memLp_two_iff_integrable_sq (measurable_pi_apply z).aestronglyMeasurable).2 (by simpa only [sq] using integrable_two C z z)
  rw [← ObsLaws.centredGaussian_cov hC x y, covariance_eq_sub (hL x) (hL y), integral_one, zero_mul, sub_zero]
  rfl

private theorem integral_four (hC : C.PosSemidef) (x y z w : X) :
    ∫ q, q x * q y * (q z * q w) ∂centredGaussian C = C x y * C z w + C x z * C y w + C x w * C y z := by
  have hG : IsGaussian (centredGaussian C) := ObsEnergy.isGaussian_centredGaussian C
  have hF : HasGaussianLaw (fun (q : X → ℝ) (i : Fin 4) => q (![x, y, z, w] i)) (centredGaussian C) :=
    { aemeasurable := (Measurable.of_eval fun i => measurable_pi_apply (![x, y, z, w] i)).aemeasurable
      isGaussian_map := by
        let A : (X → ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (![x, y, z, w] i)
        exact inferInstanceAs (IsGaussian ((centredGaussian C).map A)) }
  have h1 := (gaussianCumulants (X → ℝ) (centredGaussian C) (Fin 4) (fun i q => q (![x, y, z, w] i)) hF).2 (by simp)
  have h2 := TwoCurrents.signedCumulant_four (centredGaussian C) ![x, y, z, w] fun i => integral_one C _
  rw [signedCumulant, h1, mul_zero] at h2
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, integral_two hC] at h2
  simp only [← mul_assoc] at h2 ⊢
  linarith

/-! ### The polynomial -/

variable (C) in
/-- The Wick product `q(z) q(w) - C(z,w)`. -/
@[expose] def wick (q : X → ℝ) (j : X × X) : ℝ := q j.1 * q j.2 - C j.1 j.2

private theorem integrable_wick (j : X × X) : Integrable (fun q => wick C q j) (centredGaussian C) := (integrable_two C _ _).sub (integrable_const _)

private theorem integral_one_wick (C : Matrix X X ℝ) (x : X) (j : X × X) :
    Integrable (fun q : X → ℝ => q x * wick C q j) (centredGaussian C) ∧ ∫ q, q x * wick C q j ∂centredGaussian C = 0 := by
  have e : (fun q : X → ℝ => q x * wick C q j) = fun q => q x * (q j.1 * q j.2) - q x * C j.1 j.2 := funext fun q => mul_sub _ _ _
  rw [e]
  refine ⟨(integrable_three C _ _ _).sub ((integrable_one C x).mul_const _), ?_⟩
  rw [integral_sub (integrable_three C _ _ _) ((integrable_one C x).mul_const _), integral_three, integral_mul_const, integral_one]
  ring

private theorem integral_wick_wick (hC : C.PosSemidef) (i j : X × X) :
    Integrable (fun q : X → ℝ => wick C q i * wick C q j) (centredGaussian C) ∧
      ∫ q, wick C q i * wick C q j ∂centredGaussian C = C i.1 j.1 * C i.2 j.2 + C i.1 j.2 * C i.2 j.1 := by
  have e : (fun q : X → ℝ => wick C q i * wick C q j) = fun q => q i.1 * q i.2 * (q j.1 * q j.2) - (C j.1 j.2 * (q i.1 * q i.2) + C i.1 i.2 * wick C q j) := by
    funext q
    unfold wick
    ring
  have h1 := integrable_four C i.1 i.2 j.1 j.2
  have h2 := (integrable_two C i.1 i.2).const_mul (C j.1 j.2)
  have h3 := (integrable_wick (C := C) j).const_mul (C i.1 i.2)
  have h4 : ∫ q, wick C q j ∂centredGaussian C = 0 := by
    unfold wick
    rw [integral_sub (integrable_two C _ _) (integrable_const _), integral_two hC, integral_const, probReal_univ, one_smul, sub_self]
  rw [e]
  refine ⟨h1.sub (h2.add h3), ?_⟩
  have h5 : Integrable (fun q : X → ℝ => C j.1 j.2 * (q i.1 * q i.2) + C i.1 i.2 * wick C q j) (centredGaussian C) := h2.add h3
  rw [integral_sub h1 h5, integral_add h2 h3, integral_const_mul, integral_const_mul, h4, integral_two hC, integral_four hC]
  ring

/-- **The second moment.** The linear and the quadratic part are orthogonal. -/
theorem second_moment (hC : C.PosSemidef) (L : X → ℝ) (K : X × X → ℝ) (hK : ∀ z w, K (z, w) = K (w, z)) :
    Integrable (fun q => (∑ z, L z * q z + ∑ j, K j * wick C q j) ^ 2) (centredGaussian C) ∧
      ∫ q, (∑ z, L z * q z + ∑ j, K j * wick C q j) ^ 2 ∂centredGaussian C =
        ∑ z, ∑ w, L z * L w * C z w + 2 * ∑ i, ∑ j, K i * K j * (C i.1 j.1 * C i.2 j.2) := by
  have e : (fun q : X → ℝ => (∑ z, L z * q z + ∑ j, K j * wick C q j) ^ 2) = fun q =>
      ∑ z, ∑ w, L z * L w * (q z * q w) + (∑ z, ∑ j, 2 * (L z * K j) * (q z * wick C q j) + ∑ i, ∑ j, K i * K j * (wick C q i * wick C q j)) := by
    funext q
    have h (Y Z : Type) [Fintype Y] [Fintype Z] (f : Y → ℝ) (g : Z → ℝ) : (∑ y, f y) * ∑ z, g z = ∑ y, ∑ z, f y * g z := sum_mul_sum _ _ _ _
    rw [add_sq, sq, sq, mul_assoc, h, h, h, mul_sum, add_assoc]
    simp only [mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have i1 (z w : X) := (integrable_two C z w).const_mul (L z * L w)
  have i2 (z : X) (j : X × X) := (integral_one_wick C z j).1.const_mul (2 * (L z * K j))
  have i3 (i j : X × X) := (integral_wick_wick hC i j).1.const_mul (K i * K j)
  have j1 := integrable_finsetSum univ fun z _ => integrable_finsetSum univ fun w _ => i1 z w
  have j2 := integrable_finsetSum univ fun z _ => integrable_finsetSum univ fun j _ => i2 z j
  have j3 := integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => i3 i j
  have j23 : Integrable (fun q : X → ℝ => ∑ z, ∑ j, 2 * (L z * K j) * (q z * wick C q j) + ∑ i, ∑ j, K i * K j * (wick C q i * wick C q j)) (centredGaussian C) := j2.add j3
  have hswap : ∑ i, ∑ j, K i * K j * (C i.1 j.2 * C i.2 j.1) = ∑ i, ∑ j, K i * K j * (C i.1 j.1 * C i.2 j.2) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (Equiv.prodComm X X)]
    exact sum_congr rfl fun j _ => by rw [Equiv.prodComm_apply, Prod.swap, hK j.2 j.1]
  rw [e]
  refine ⟨j1.add j23, ?_⟩
  rw [integral_add j1 j23, integral_add j2 j3]
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum univ fun w _ => i1 z w, integral_finsetSum _ fun z _ => integrable_finsetSum univ fun j _ => i2 z j,
    integral_finsetSum _ fun i _ => integrable_finsetSum univ fun j _ => i3 i j]
  simp only [integral_finsetSum _ fun w _ => i1 _ w, integral_finsetSum _ fun j _ => i2 _ j, integral_finsetSum _ fun j _ => i3 _ j, integral_const_mul,
    integral_two hC, (integral_one_wick C _ _).2, (integral_wick_wick hC _ _).2, mul_zero, sum_const_zero, zero_add, mul_add, sum_add_distrib, hswap]
  ring

end Phi44Eps.Proofs.Chaos
