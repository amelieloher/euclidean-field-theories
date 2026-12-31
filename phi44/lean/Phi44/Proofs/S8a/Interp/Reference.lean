module

public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7.ReferenceChain
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.S7b.Ord5.QuadraticLaw
import Phi44.Proofs.S7b.Ord5.GaussianMean
import Phi44.Proofs.S7b.Calc.Image
import Mathlib.Tactic.Ring

/-! # The unperturbed conditional law and its partition function

The matrix identities of the reference chain give the completion of the
square in paper lines 1892 and 1894. Bayes' formula gives the averaging identity.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n] {m : ℕ} {ν t : ℝ}

private theorem interp_precision_posDef
    (hC : (refCov b m (b * n) ν t).PosDef) :
    ((refCov b m (b * n) ν t)⁻¹ + (blockAvg b n)ᵀ * blockAvg b n).PosDef :=
  hC.inv.add_posSemidef (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (blockAvg b n))

/-- The zero endpoint of the interpolation is the translated conditional Gaussian. -/
public theorem interp_reference_law (hquad : GibbsLaw.quadratic.Stmt)
    (hC : (refCov b m (b * n) ν t).PosDef) (p : TorusField n) :
    conditionalLaw b (refQuad b m (b * n) ν t) p =
      ((multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite (b * n))) (refGamma b m n ν t)).map
        WithLp.ofLp).map (fun x => (refJ b m n ν t *ᵥ p) + x) := by
  rw [← ordFive_gaussian_translate]
  exact ordFive_quadratic_law hquad _ (interp_precision_posDef hC) p

private theorem reference_square (hchain : ReferenceChain.Stmt)
    (hodd : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (hC : (refCov b m (b * n) ν t).PosDef)
    (hS : (refCov b (m + 1) n ν ((b : ℝ)^2 * t)).PosDef)
    (p : TorusField n) (x : TorusField (b * n)) :
    let T := blockAvg b n
    let B := (refCov b m (b * n) ν t)⁻¹ + Tᵀ * T
    let j := refJ b m n ν t *ᵥ p
    conditionalPotential b (refQuad b m (b * n) ν t) p x =
      (1 / 2 * ((x - j) ⬝ᵥ (B *ᵥ (x - j)))) + refQuad b (m + 1) n ν ((b : ℝ)^2 * t) p := by
  let T := blockAvg b n
  let C := refCov b m (b * n) ν t
  let S := refCov b (m + 1) n ν ((b : ℝ)^2 * t)
  let B := C⁻¹ + Tᵀ * T
  let J := refJ b m n ν t
  let j := J *ᵥ p
  have hB : B.PosDef := interp_precision_posDef hC
  obtain ⟨hstep, _, hJ⟩ := hchain b hodd n m ν t hν ht
  change S = T * C * Tᵀ + 1 at hstep
  change J = C * Tᵀ * S⁻¹ at hJ
  have hBJ : B * J = Tᵀ := by
    change B * (B⁻¹ * Tᵀ) = Tᵀ
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit), Matrix.one_mul]
  have hTJ : T * J = 1 - S⁻¹ := by
    rw [hJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show T * C * Tᵀ = S - 1 by rw [hstep, add_sub_cancel_right],
      Matrix.sub_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit), Matrix.one_mul]
  have hBj : B *ᵥ j = Tᵀ *ᵥ p := by rw [show j = J *ᵥ p from rfl, Matrix.mulVec_mulVec, hBJ]
  have hTj : T *ᵥ j = p - S⁻¹ *ᵥ p := by
    rw [show j = J *ᵥ p from rfl, Matrix.mulVec_mulVec, hTJ, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hBs : Bᵀ = B := (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq
  have hcross : j ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (Tᵀ *ᵥ p) := by
    rw [← Matrix.dotProduct_transpose_mulVec B x j, hBs, hBj]
  have hdiag : j ⬝ᵥ (B *ᵥ j) = p ⬝ᵥ p - p ⬝ᵥ (S⁻¹ *ᵥ p) := by
    rw [hBj, Matrix.dotProduct_transpose_mulVec, hTj, dotProduct_sub]
  have hsq : (∑ y, ((T *ᵥ x) y - p y) ^ 2) =
      (T *ᵥ x) ⬝ᵥ (T *ᵥ x) - 2 * (x ⬝ᵥ (Tᵀ *ᵥ p)) + (p ⬝ᵥ p) := by
    rw [Matrix.dotProduct_transpose_mulVec]
    simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x)) + 1 / 2 * ∑ y, ((T *ᵥ x) y - p y)^2 =
    1 / 2 * ((x - j) ⬝ᵥ (B *ᵥ (x - j))) + 1 / 2 * (p ⬝ᵥ (S⁻¹ *ᵥ p))
  rw [hsq, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, hBj]
  rw [hBj] at hdiag
  rw [hdiag]
  rw [show B = C⁻¹ + Tᵀ * T from rfl, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec]
  simp only [Matrix.dotProduct_transpose_mulVec]
  ring

/-- The Gaussian image energy is the coarse reference quadratic up to a single additive constant. -/
public theorem interp_reference_image (hquad : GibbsLaw.quadratic.Stmt)
    (hchain : ReferenceChain.Stmt) (hodd : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (hC : (refCov b m (b * n) ν t).PosDef)
    (hS : (refCov b (m + 1) n ν ((b : ℝ)^2 * t)).PosDef) :
    ∃ c : ℝ, ∀ p : TorusField n, rgStep b n (refQuad b m (b * n) ν t) p =
      refQuad b (m + 1) n ν ((b : ℝ)^2 * t) p + c := by
  let B := (refCov b m (b * n) ν t)⁻¹ + (blockAvg b n)ᵀ * blockAvg b n
  let P (x : TorusField (b * n)) := 1 / 2 * (x ⬝ᵥ (B *ᵥ x))
  have hZ : 0 < ∫ x, Real.exp (-P x) := by
    simpa only [P, zero_dotProduct, sub_zero] using
      (hquad _ B 0 (interp_precision_posDef hC)).1.2
  refine ⟨-Real.log (∫ x, Real.exp (-P x)), fun p => ?_⟩
  let j := refJ b m n ν t *ᵥ p
  let q := refQuad b (m + 1) n ν ((b : ℝ)^2 * t) p
  change -Real.log (∫ x, stepKernel b n (refQuad b m (b * n) ν t) p x) = q + _
  simp_rw [stepKernel_eq_exp_neg_conditionalPotential, reference_square hchain hodd hν ht hC hS]
  change -Real.log (∫ x, Real.exp (-(P (x - j) + q))) = _
  simp_rw [neg_add, Real.exp_add, integral_mul_const]
  have htrans : ∫ x, Real.exp (-P (x - j)) = ∫ x, Real.exp (-P x) := by
    simpa only [Function.comp_def, sub_eq_add_neg, add_comm] using
      (measurePreserving_add_left (volume : Measure (TorusField (b * n))) (-j)).integral_comp
        (MeasurableEquiv.addLeft (-j)).measurableEmbedding (fun x => Real.exp (-P x))
  rw [htrans, Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Integrating the reference posterior against the coarse reference recovers the fine reference. -/
public theorem interp_reference_average (hquad : GibbsLaw.quadratic.Stmt)
    (hchain : ReferenceChain.Stmt) (hodd : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (hC : (refCov b m (b * n) ν t).PosDef)
    (hS : (refCov b (m + 1) n ν ((b : ℝ)^2 * t)).PosDef)
    {F : TorusField (b * n) → ℝ} (hF : Measurable F) (hFi : Integrable F (refLaw b m (b * n) ν t))
    (hE : Measurable fun p : TorusField n =>
      ∫ x, F x ∂conditionalLaw b (refQuad b m (b * n) ν t) p) :
    (∀ p : TorusField n, Integrable F (conditionalLaw b (refQuad b m (b * n) ν t) p)) ∧
    Integrable (fun p : TorusField n => ∫ x, F x ∂conditionalLaw b (refQuad b m (b * n) ν t) p)
      (refLaw b (m + 1) n ν ((b : ℝ)^2 * t)) ∧
    (∫ p : TorusField n, ∫ x, F x ∂conditionalLaw b (refQuad b m (b * n) ν t) p
      ∂refLaw b (m + 1) n ν ((b : ℝ)^2 * t)) = ∫ x, F x ∂refLaw b m (b * n) ν t := by
  let H := refQuad b m (b * n) ν t
  let P := (refLaw b m (b * n) ν t).prod (stdGaussianField (TorusSite n))
  let obs (w : TorusField (b * n) × TorusField n) := (blockAvg b n *ᵥ w.1) + w.2
  have : IsProbabilityMeasure (refLaw b m (b * n) ν t) := by unfold refLaw; infer_instance
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have hobs : Measurable obs := by unfold obs Matrix.mulVec dotProduct; fun_prop
  have hHm : Measurable H := by unfold H refQuad Matrix.mulVec dotProduct; fun_prop
  have hlaw (l N : ℕ) [NeZero N] (τ : ℝ) (hp : (refCov b l N ν τ).PosDef) :
      gibbsLaw (refQuad b l N ν τ) = refLaw b l N ν τ := by
    change (gibbsLaw fun x => 1 / 2 * (x ⬝ᵥ ((refCov b l N ν τ)⁻¹ *ᵥ x))) = _
    simpa only [zero_dotProduct, sub_zero, Matrix.mulVec_zero, WithLp.toLp_zero,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), refLaw] using
      (hquad _ (refCov b l N ν τ)⁻¹ 0 hp.inv).2
  have hfst : P.map Prod.fst = refLaw b m (b * n) ν t := measurePreserving_fst.map_eq
  have hsnd : P.map Prod.snd = stdGaussianField (TorusSite n) := measurePreserving_snd.map_eq
  obtain ⟨_, _, _, hpost, hmarg⟩ := observationPosterior (TorusSite (b * n)) (TorusSite n) _ P
    H (blockAvg b n) Prod.fst Prod.snd hHm measurable_fst measurable_snd
    (indepFun_prod measurable_id measurable_id) (hfst.trans (hlaw m (b * n) t hC).symm) hsnd
  obtain ⟨c, hc⟩ := interp_reference_image hquad hchain hodd hν ht hC hS
  have hmap : P.map obs = refLaw b (m + 1) n ν ((b : ℝ)^2 * t) := by
    change P.map obs = _ at hmarg
    change _ = gibbsLaw (rgStep b n H) at hmarg
    rw [hmarg, funext hc, ordFive_gibbs_add_const, hlaw _ _ _ hS]
  have hFin : Integrable (fun w : TorusField (b * n) × TorusField n => F w.1) P :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_fst.aemeasurable).mp (hfst.symm ▸ hFi)
  obtain ⟨hlocal, hcond⟩ := hpost F hF hFin
  change P[fun w => F w.1 | MeasurableSpace.comap obs inferInstance] =ᵐ[P]
    fun w => ∫ x, F x ∂conditionalLaw b H (obs w) at hcond
  refine ⟨hlocal, ?_, ?_⟩
  · rw [← hmap]
    apply (integrable_map_measure hE.aestronglyMeasurable hobs.aemeasurable).mpr
    exact integrable_condExp.congr hcond
  · rw [← hmap, integral_map hobs.aemeasurable hE.aestronglyMeasurable,
      ← integral_congr_ae hcond, integral_condExp hobs.comap_le,
      ← integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable, hfst]

end Phi44.Proofs
