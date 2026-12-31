module

public import Phi44.Proofs.S1011.Cum.Posterior
public import Phi44.Defs.S1011.Chains
public import Phi44.Statements.Foundations.S7.ReferenceChain
import Phi44.Proofs.S1011.Cum.GaussianWick
import Phi44.Proofs.S1011.Cum.GeneratorIntegral
import Phi44.Proofs.S1011.Cum.WickAverage
import Phi44.Proofs.S1011.Cum.ShiftJet
import Phi44.Proofs.S1011.Cum.DerivativeContraction
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fourth Wick products under a Gaussian posterior

Equation 3640 in Lemma 11.7 follows by differentiating the posterior
generating-function identity in four unit directions.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ContDiff

namespace Phi44.Proofs.Cum

variable {N P : ℕ} [NeZero N] [NeZero P]

private noncomputable def dotMap {X : Type*} [Fintype X] : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj i)
    (ContinuousLinearMap.proj i)

private theorem dotMap_apply {X : Type*} [Fintype X] (x y : X → ℝ) :
    dotMap x y = x ⬝ᵥ y := by
  simp only [dotMap, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.mul_apply']
  rfl

/-- Gaussian conditional expectation contracts the fourth Wick polynomial
with one reverse mean factor per index. -/
theorem integral_wickProduct_posterior
    (C G : Matrix (TorusSite N) (TorusSite N) ℝ) (D : Matrix (TorusSite P) (TorusSite P) ℝ)
    (J : Matrix (TorusSite N) (TorusSite P) ℝ) (hG : G.PosSemidef)
    (hC : Cᵀ = C) (hD : Dᵀ = D) (hcov : C = G + J * D * Jᵀ)
    (z : TorusField P) (y : Fin 4 → TorusSite N) :
    (∫ x, wickProduct C 4 y x
      ∂(multivariateGaussian (WithLp.toLp 2 (J *ᵥ z)) G).map WithLp.ofLp) =
      contract (fun _ => Jᵀ) (fun u => wickProduct D 4 u z) y := by
  let γ := multivariateGaussian (WithLp.toLp 2 (J *ᵥ z)) G
  let μ := γ.map WithLp.ofLp
  let E : EuclideanSpace ℝ (TorusSite N) ≃L[ℝ] TorusField N :=
    PiLp.continuousLinearEquiv 2 ℝ _
  let _ : IsGaussian μ := isGaussian_map_equiv E
  let L : TorusField N →L[ℝ] TorusField P := Jᵀ.mulVecLin.toContinuousLinearMap
  let Q : TorusField N → ℝ := fun f => -(1 / 2 : ℝ) * (f ⬝ᵥ (C *ᵥ f))
  let Z : TorusField P → ℝ := fun f => Real.exp (f ⬝ᵥ z - 1 / 2 * (f ⬝ᵥ (D *ᵥ f)))
  let e (i : Fin 4) : TorusField N := Pi.single (y i) 1
  have hQ : ContDiff ℝ ∞ Q := by
    let B : TorusField N →L[ℝ] TorusField N := C.mulVecLin.toContinuousLinearMap
    change ContDiff ℝ ∞ (fun f => -(1 / 2 : ℝ) * (f ⬝ᵥ B f))
    simp_rw [← dotMap_apply]
    exact contDiff_const.mul (dotMap.contDiff.clm_apply B.contDiff)
  have hZ : ContDiff ℝ ∞ Z := by
    let B : TorusField P →L[ℝ] TorusField P := D.mulVecLin.toContinuousLinearMap
    change ContDiff ℝ ∞ (fun f => Real.exp (f ⬝ᵥ z - 1 / 2 * (f ⬝ᵥ B f)))
    simp_rw [← dotMap_apply]
    exact (dotMap.contDiff.clm_apply contDiff_const).sub
      (contDiff_const.mul (dotMap.contDiff.clm_apply B.contDiff)) |>.exp
  have hl (x f : TorusField N) : dotMap x f + Q f = f ⬝ᵥ x - 1 / 2 * (f ⬝ᵥ (C *ᵥ f)) := by
    simp only [dotMap_apply, Q, dotProduct_comm x, neg_mul, sub_eq_add_neg]
  have hmap (f : TorusField N) :
      (∫ x, Real.exp (dotMap x f + Q f) ∂μ) = Z (L f) := by
    have hh := integral_wick_generator_posterior G C D J hG hcov z (WithLp.toLp 2 f)
    have hinner (x : EuclideanSpace ℝ (TorusSite N)) :
        ⟪WithLp.toLp 2 f, x⟫ = f ⬝ᵥ x.ofLp := by
      rw [dotProduct_comm]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    simp_rw [hinner] at hh
    simp_rw [hl]
    rw [show μ = γ.map E by rfl, integral_map E.continuous.aemeasurable (by
      fun_prop : AEStronglyMeasurable (fun x : TorusField N =>
        Real.exp (f ⬝ᵥ x - 1 / 2 * (f ⬝ᵥ (C *ᵥ f)))) (γ.map E))]
    have hal (u : ℝ) : u / 2 = 1 / 2 * u := by ring
    rw [hal (f ⬝ᵥ (C *ᵥ f)), hal ((Jᵀ *ᵥ f) ⬝ᵥ (D *ᵥ (Jᵀ *ᵥ f)))] at hh
    exact hh
  have hhexp := integrable_exp_norm_gaussian μ
  obtain ⟨hint, hjet⟩ :=
    iteratedFDeriv_integral_generator μ hhexp Q dotMap hQ (fun _ => 1) measurable_const 1 0
      (by simp) 4 0
  simp only [mul_one, one_smul] at hint hjet
  rw [funext hmap] at hjet
  change iteratedFDeriv ℝ 4 (Z ∘ L) 0 = _ at hjet
  rw [L.iteratedFDeriv_comp_right hZ 0 (by norm_num)] at hjet
  have he := congrArg (fun M : (TorusField N) [×4]→L[ℝ] ℝ => M e) hjet
  change _ = (∫ x, iteratedFDeriv ℝ 4 (fun w => Real.exp (dotMap x w + Q w)) 0 ∂μ) e at he
  rw [ContinuousMultilinearMap.integral_apply hint] at he
  have hlhs (x : TorusField N) :
      iteratedFDeriv ℝ 4 (fun w => Real.exp (dotMap x w + Q w)) 0 e = wickProduct C 4 y x := by
    simp_rw [hl]
    exact generator_derivative_wickProduct C hC x y
  simp_rw [hlhs] at he
  change (∫ x, wickProduct C 4 y x ∂μ) = _
  rw [← he, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ 4 Z 0 (fun i => Jᵀ *ᵥ Pi.single (y i) 1) = _
  rw [multilinear_matrix_directions]
  simp only [Z, generator_derivative_wickProduct D hD, contract]

/-- The fourth Wick recursion for a reference link, with the masses as
specified by e.reverse. -/
theorem condExp_reference_wickProduct (hquad : GibbsLaw.quadratic.Stmt)
    (hchain : ReferenceChain.Stmt) (b : ℕ) [NeZero b] (hb : Odd b)
    (m N : ℕ) [NeZero N] (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t)
    (hC : (refCov b m (b * N) ν t).PosDef)
    (hD : (refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t)).PosDef)
    (y : Fin 4 → TorusSite (b * N)) (z : TorusField N) :
    condExp b (fun x => 1 / 2 * (x ⬝ᵥ ((refCov b m (b * N) ν t)⁻¹ *ᵥ x)))
      (wickProduct (refCov b m (b * N) ν t) 4 y) z =
      contract (fun _ => (refJ b m N ν t)ᵀ)
        (fun u => wickProduct (refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t)) 4 u z) y := by
  let T := blockAvg b N
  have hG : (refGamma b m N ν t).PosSemidef := by
    change (((refCov b m (b * N) ν t)⁻¹ + Tᵀ * T)⁻¹).PosSemidef
    have hT : (Tᵀ * T).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T
    exact (hC.inv.add_posSemidef hT).inv.posSemidef
  unfold condExp
  rw [conditionalLaw_reference hquad b m N ν t hC z]
  exact integral_wickProduct_posterior _ _ _ _ hG hC.isHermitian.isSymm.eq hD.isHermitian.isSymm.eq
    (hchain b hb N m ν t hν ht).2.1 z y

end Phi44.Proofs.Cum
