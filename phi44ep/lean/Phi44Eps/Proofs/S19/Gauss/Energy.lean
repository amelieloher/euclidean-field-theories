module

public import Phi44Eps.Proofs.S19.Gauss.Mean
public import Phi44Eps.Statements.Foundations.FndB.Stationary
public import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.QuadraticLaw
import Phi44Eps.Proofs.S19.Gauss.Matrices
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The two energies of the coupling

Paper `paper/phi44eps.tex`, lines 8395–8400. The diffusion e.upper.diffusion has the energy `blockEnergy B h`, with the drift `h - 𝒮k - D m̃(k)`. "The same equation without `m̃`" is the diffusion with the quadratic energy
`½⟨k - h̄, A(k - h̄)⟩ + c`, `A = D⁻¹𝒮 = D⁻¹ - G_r`, with the drift `h - 𝒮k`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal MatrixOrder

namespace Phi44Eps.Proofs.GaussReduction

/-! ### A quadratic energy -/

section Quadratic

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The normalised quadratic energy with the matrix `A` and the mean `a`. -/
@[expose] noncomputable def quadEnergy (A : Matrix X X ℝ) (a k : X → ℝ) : ℝ := (k - a) ⬝ᵥ (A *ᵥ (k - a)) / 2 + Real.log √((2 * Real.pi) • A⁻¹).det

private theorem isProbabilityMeasure_quadEnergy {A : Matrix X X ℝ} (hA : A.PosDef) (a : X → ℝ) : IsProbabilityMeasure (gibbsMeasure (quadEnergy A a)) := by
  have hdet : 0 < ((2 * Real.pi) • A⁻¹).det := (hA.inv.smul (by positivity : (0 : ℝ) < 2 * Real.pi)).det_pos
  have h1 : IsProbabilityMeasure (centredGaussian A⁻¹) := (ObsEnergy.isGaussian_centredGaussian A⁻¹).toIsProbabilityMeasure
  have e (k : X → ℝ) : Real.exp (-quadEnergy A a k) = gaussianDensity A⁻¹ 0 (k - a) := by
    rw [quadEnergy, gaussianDensity, Matrix.nonsing_inv_nonsing_inv _ hA.det_pos.ne'.isUnit, sub_zero, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (Real.sqrt_pos.2 hdet), neg_div, mul_comm]
  refine ⟨?_⟩
  rw [gibbsMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp only [e]
  rw [lintegral_sub_right_eq_self (fun k => ENNReal.ofReal (gaussianDensity A⁻¹ 0 k)) a]
  have h2 := h1.measure_univ
  rwa [ObsEnergy.centredGaussian_eq_withDensity hA.inv, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h2

private theorem spinHessian_quadEnergy {A : Matrix X X ℝ} (hA : A.PosDef) (a k : X → ℝ) : spinHessian (quadEnergy A a) k = A := by
  have hg : spinGradient (quadEnergy A a) = fun k => A *ᵥ (k - a) := funext fun k => OrnsteinUhlenbeck.spinGradient_quadratic hA a _ k
  have hs : Aᵀ = A := by simpa using hA.isHermitian.eq
  ext x y
  rw [spinHessian]
  simp only [hg]
  let L : (X → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y).comp (Matrix.toLin' A).toContinuousLinearMap
  have h1 : HasFDerivAt (fun k : X → ℝ => (A *ᵥ (k - a)) y) L k := by
    have h2 : (fun k : X → ℝ => (A *ᵥ (k - a)) y) = fun k => L k - (A *ᵥ a) y := by
      funext k
      rw [Matrix.mulVec_sub]
      rfl
    rw [h2]
    exact L.hasFDerivAt.sub_const _
  rw [h1.fderiv]
  change (A *ᵥ Pi.single x 1) y = A x y
  rw [Matrix.mulVec_single_one]
  exact congrFun (congrFun hs x) y

theorem isGibbsEnergy_quadEnergy {A : Matrix X X ℝ} (hA : A.PosDef) (a : X → ℝ) : IsGibbsEnergy (quadEnergy A a) := by
  have hP := isProbabilityMeasure_quadEnergy hA a
  have hG : IsGaussian (gibbsMeasure (quadEnergy A a)) := (OrnsteinUhlenbeck.gibbsMeasure_quadratic hA a _ hP).1
  refine ⟨?_, ⟨0, fun k => ?_⟩, ⟨‖(Matrix.toLin' A).toContinuousLinearMap‖ * (1 + ‖a‖), 1, fun k => ?_⟩, hP, fun p => ?_⟩
  · unfold quadEnergy
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    fun_prop
  · rw [spinHessian_quadEnergy hA, neg_zero, zero_smul, sub_zero]
    exact hA.posSemidef
  · rw [show spinGradient (quadEnergy A a) k = A *ᵥ (k - a) from OrnsteinUhlenbeck.spinGradient_quadratic hA a _ k, pow_one, mul_assoc]
    refine ((Matrix.toLin' A).toContinuousLinearMap.le_opNorm (k - a)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    nlinarith [norm_sub_le k a, norm_nonneg k, norm_nonneg a]
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp only [pow_zero]
      exact integrable_const 1
    · exact (IsGaussian.memLp_id (gibbsMeasure (quadEnergy A a)) p (ENNReal.natCast_ne_top p)).integrable_norm_pow hp.ne'

end Quadratic

/-! ### The block -/

variable {B : UpperBlock} {C c : ℝ}

/-- `A = D⁻¹𝒮`. -/
@[expose] noncomputable def precision (B : UpperBlock) : B.Mat := B.D⁻¹ - B.G 0

theorem D_mul_precision (H : BlockBds C c B) : B.D * precision B = B.S := by
  rw [precision, Matrix.mul_sub, Matrix.mul_nonsing_inv _ (Transport.isUnit_D H.contractive), UpperBlock.S]

theorem S_posDef (H : BlockBds C c B) : B.S.PosDef := by
  have h := S_sub_posSemidef H.contractive H.mass_le
  have h1 : ((B.ρ / 2) • (1 : B.Mat)).PosDef := Matrix.PosDef.one.smul (half_pos H.rho_pos)
  have h2 := h1.add_posSemidef h
  rwa [add_sub_cancel] at h2

theorem inv_D_comm (B : UpperBlock) : B.S⁻¹ * B.D = B.D * B.S⁻¹ := (isConv_S B).inv.mul_comm (isConv_D B)

theorem inv_precision (H : BlockBds C c B) : (precision B)⁻¹ = B.D * B.S⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← inv_D_comm B, Matrix.mul_assoc, D_mul_precision H, Matrix.nonsing_inv_mul _ H.isUnit_S]

theorem precision_posDef (H : BlockBds C c B) : (precision B).PosDef := by
  have hD := Transport.D_posDef H.contractive
  have e : precision B = B.D⁻¹ * B.S := by rw [← D_mul_precision H, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Transport.isUnit_D H.contractive), Matrix.one_mul]
  have h1 : (precision B).PosSemidef := by
    rw [e]
    exact Matrix.nonneg_iff_posSemidef.1 (Commute.mul_nonneg (A := Matrix (TorusSite B.N) (TorusSite B.N) ℝ) (a := B.D⁻¹) (b := B.S) hD.inv.posSemidef.nonneg (S_posDef H).posSemidef.nonneg ((isConv_D B).inv.mul_comm (isConv_S B)))
  refine h1.posDef_iff_isUnit.2 ?_
  rw [e]
  exact hD.inv.isUnit.mul (S_posDef H).isUnit

/-- The energy of the equation without `m̃`. -/
@[expose] noncomputable def freeEnergy (B : UpperBlock) (h : B.Fld) : B.Fld → ℝ := quadEnergy (precision B) (B.hbar h)

theorem isPerturbation_free (H : BlockBds C c B) (h : B.Fld) : IsPositivePerturbation B.D (B.D * B.G 0) (fun _ => B.G 0) (freeEnergy B h) where
  energy := isGibbsEnergy_quadEnergy (precision_posDef H) _
  posDef := Transport.D_posDef H.contractive
  hessian k := spinHessian_quadEnergy (precision_posDef H) _ k
  nonneg _ x y := Finset.sum_nonneg fun z _ => mul_nonneg (Transport.D_nonneg H.contractive x z) (Transport.G_nonneg H.contractive 0 z y)
  le _ _ _ := le_rfl
  row_sum := (Transport.isPerturbation H.contractive h).row_sum

variable {b : B.Mat}

/-- The drift of the equation without `m̃`. -/
theorem drift_free (H : BlockBds C c B) (hb : bᵀ * b = B.D) (h k : B.Fld) : diffusionDrift b (freeEnergy B h) k = -k + (B.D * B.G 0) *ᵥ k + h := by
  have e : spinGradient (freeEnergy B h) k = precision B *ᵥ (k - B.hbar h) := OrnsteinUhlenbeck.spinGradient_quadratic (precision_posDef H) _ _ k
  have e1 : B.S *ᵥ B.hbar h = h := by rw [UpperBlock.hbar, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ H.isUnit_S, Matrix.one_mulVec]
  rw [diffusionDrift, hb, e, Matrix.mulVec_mulVec, D_mul_precision H, Matrix.mulVec_sub, e1, UpperBlock.S, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

theorem gradient_block (H : BlockBds C c B) (h k : B.Fld) : spinGradient (Transport.blockEnergy B h) k = B.D⁻¹ *ᵥ (k - h) - fieldMean (B.law k) :=
  have hB := H.contractive
  ((observationEnergy B.N B.ε B.g B.lam (.ofReal B.R) h B.r hB.nonneg hB.le hB.ferroParam (Transport.isChainBase hB h) hB.pos (Transport.length_lt hB)).2.2.2.2.2 k).1

/-- The drift of e.upper.diffusion. -/
theorem drift_block (H : BlockBds C c B) (hb : bᵀ * b = B.D) (h k : B.Fld) :
    diffusionDrift b (Transport.blockEnergy B h) k = -k + (B.D * B.G 0) *ᵥ k + h - B.D *ᵥ meanDefect B k := by
  rw [diffusionDrift, hb, gradient_block H, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Transport.isUnit_D H.contractive), Matrix.one_mulVec, meanDefect, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]
  abel

end Phi44Eps.Proofs.GaussReduction
