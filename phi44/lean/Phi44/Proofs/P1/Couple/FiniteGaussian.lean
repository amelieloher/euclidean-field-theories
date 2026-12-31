module

public import Phi44.Statements.S1011.OneLink
public import Phi44.Defs.P1.GaussianCoupling

/-!
# Centred Gaussian fields pulled back from a torus

Construction of the Gaussian with the spin covariance in Step 1, paper
lines 3281–3283, and its periodic interpretation in Step 4.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem continuous_dotProduct (w : X → ℝ) : Continuous (fun z => w ⬝ᵥ z) := by
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- The variance of every linear pairing of a finite centred Gaussian is
the corresponding value of its covariance quadratic form. -/
public theorem centredGaussian_dotProduct (S : Matrix X X ℝ) (hS : S.PosSemidef) (w : X → ℝ) :
    (centredGaussian S).map (fun z => w ⬝ᵥ z) =
      gaussianReal 0 (w ⬝ᵥ (S *ᵥ w)).toNNReal := by
  have hw : (fun z : EuclideanSpace ℝ X => w ⬝ᵥ WithLp.ofLp z) =
      fun z => ⟪WithLp.toLp 2 w, z⟫ := by
    funext z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [centredGaussian, Measure.map_map (continuous_dotProduct w).measurable (by fun_prop)]
  change ((multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ X => w ⬝ᵥ WithLp.ofLp z)) = _
  rw [hw]
  apply Measure.ext_of_charFun
  funext t
  let e := WithLp.toLp 2 w
  have hchar := charFun_map_eq_charFun_map_inner_one (μ := multivariateGaussian 0 S)
    measurable_id.aemeasurable (t • e)
  have he : (fun z : EuclideanSpace ℝ X => ⟪id z, t • e⟫) =
      (fun r : ℝ => t * r) ∘ (fun z => ⟪e, z⟫) := by
    funext z
    change ⟪z, t • e⟫ = t * ⟪e, z⟫
    rw [real_inner_smul_right, real_inner_comm e z]
  rw [Measure.map_id, he, ← Measure.map_map (by fun_prop) (by fun_prop),
    charFun_map_mul, mul_one] at hchar
  change charFun ((multivariateGaussian 0 S).map (fun z => ⟪e, z⟫)) t = _
  rw [← hchar, charFun_multivariateGaussian hS, charFun_gaussianReal]
  have hnn : 0 ≤ w ⬝ᵥ (S *ᵥ w) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg w
  have hwsmul : (t • e).ofLp = t • w := rfl
  rw [hwsmul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul,
    Real.coe_toNNReal _ hnn, smul_eq_mul]
  push_cast
  ring_nf

private noncomputable def pushWeights (k : Site → X) (v : Site →₀ ℝ) (i : X) : ℝ :=
  ∑ x ∈ v.support, if k x = i then v x else 0

private theorem dotProduct_pushWeights (k : Site → X) (v : Site →₀ ℝ) (z : X → ℝ) :
    pushWeights k v ⬝ᵥ z = finsuppPairing v (z ∘ k) := by
  simp only [dotProduct, pushWeights, finsuppPairing, Finsupp.sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, Function.comp_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem pushWeights_quadratic (k : Site → X) (v : Site →₀ ℝ) (S : Matrix X X ℝ) :
    pushWeights k v ⬝ᵥ (S *ᵥ pushWeights k v) = gaussianQuadratic (fun x y => S (k x) (k y)) v := by
  rw [dotProduct_pushWeights]
  unfold finsuppPairing gaussianQuadratic
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct_comm (S (k x)), dotProduct_pushWeights,
    finsuppPairing, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- A periodic lift of a finite centred Gaussian is a centred Gaussian
field on the lattice with the pulled-back covariance. -/
public theorem centredGaussian_field (S : Matrix X X ℝ) (hS : S.PosSemidef) (k : Site → X) :
    IsCenteredGaussianField ((centredGaussian S).map fun z => z ∘ k)
      (fun x y => S (k x) (k y)) := by
  have hk : Measurable (fun z : X → ℝ => z ∘ k) := Measurable.of_eval fun x =>
    measurable_pi_apply (k x)
  have hc : IsProbabilityMeasure (centredGaussian S) := by
    unfold centredGaussian
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine ⟨inferInstance, fun x y => ?_, fun v => ?_⟩
  · have h := congrFun (congrFun hS.isHermitian.eq (k x)) (k y)
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h.symm
  · rw [← pushWeights_quadratic]
    refine ⟨hS.dotProduct_mulVec_nonneg _, ?_⟩
    have hv : Measurable (finsuppPairing v) := by
      unfold finsuppPairing Finsupp.sum
      exact Finset.measurable_sum _ fun x _ => measurable_const.mul (measurable_pi_apply x)
    rw [Measure.map_map hv hk, ← centredGaussian_dotProduct S hS (pushWeights k v)]
    congr 1
    funext z
    exact (dotProduct_pushWeights k v z).symm

end Phi44.Proofs
