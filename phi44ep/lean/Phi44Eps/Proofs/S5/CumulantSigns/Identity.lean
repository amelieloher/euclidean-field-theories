module

public import Phi44Eps.Proofs.S5.CumulantSigns.Coupling
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# Cancellation in the derivative of a coupling insertion

The two differentiated covariance identities cancel the products of derivatives
of the full logarithmic partition function. The remaining factors are
derivatives of the partition functions on the complements, as in line 903.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace Phi44Eps.Proofs.CumulantSigns

open Signs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The original sites removed by an augmented cluster. -/
@[expose] public def removed (U : Finset (Option X)) : Finset X := univ.filter fun z => some z ∈ U

/-- The normalised logarithmic partition function with the cluster removed. -/
@[expose] public noncomputable def cutPsi (J : Matrix X X ℝ) (U : Finset (Option X)) : (X → ℝ) → ℂ :=
  psi (cut (removed U) J) ∘ maskL (removed U)

/-- The exponential of the normalised increment associated with a cluster. -/
@[expose] public noncomputable def clusterExp (J : Matrix X X ℝ) (U : Finset (Option X)) : (X → ℝ) → ℂ :=
  Complex.exp ∘ ((fun _ => 2) * (psi J - cutPsi J U))

public theorem cutPsi_smooth (J : Matrix X X ℝ) (U : Finset (Option X)) : ContDiff ℝ ∞ (cutPsi J U) :=
  (psi_smooth (cut (removed U) J)).comp (maskL (removed U)).contDiff

public theorem clusterExp_smooth (J : Matrix X X ℝ) (U : Finset (Option X)) : ContDiff ℝ ∞ (clusterExp J U) :=
  (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).comp (contDiff_const.mul ((psi_smooth _).sub (cutPsi_smooth _ _)))

private theorem covariance_as_exp {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (x y : X) :
    ∃ w : Finset (Option X) → ℝ, (∀ U, 0 ≤ w U) ∧
      direction (basis x) (direction (basis y) (psi J)) =
        fun h => ∑ U, (w U : ℂ) * clusterExp J U h := by
  obtain ⟨w, hw, hcov⟩ := covariance_cluster hJ x y
  refine ⟨w, hw, funext fun h => ?_⟩
  rw [direction_direction_psi, hcov, Complex.ofReal_sum]
  refine sum_congr rfl fun U _ => ?_
  simp only [Complex.ofReal_mul, clusterExp, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, cutPsi, psi, maskL_eq,
    neg_sub_neg]
  rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_sub]
  rfl

omit [DecidableEq X] in
private theorem dir_const_mul (v : X → ℝ) (c : ℂ) {f : (X → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) :
    direction v ((fun _ => c) * f) = (fun _ => c) * direction v f := by
  rw [direction_mul v contDiff_const hf, direction_const, zero_mul, zero_add]

omit [DecidableEq X] in
private theorem dir_fin_sum {κ : Type} [Fintype κ] {f : κ → (X → ℝ) → ℂ}
    (v : X → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    direction v (fun h => ∑ i, f i h) = fun h => ∑ i, direction v (f i) h := by
  funext h
  rw [direction, fderiv_fun_sum (fun i _ => hf i |>.differentiable (by simp) h)]
  change Complex.I * (ContinuousLinearMap.apply ℝ ℂ v) (∑ i, fderiv ℝ (f i) h) = _
  rw [map_sum, mul_sum]
  rfl

omit [DecidableEq X] in
private theorem dir_sub (v : X → ℝ) {f g : (X → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    direction v (f - g) = direction v f - direction v g := by
  funext h
  have hd := (hf.differentiable (by simp) h).hasFDerivAt.sub (hg.differentiable (by simp) h).hasFDerivAt
  simp only [direction, hd.fderiv, sub_apply, Pi.sub_apply, mul_sub]

private theorem dir_clusterExp (J : Matrix X X ℝ) (U : Finset (Option X)) (v : X → ℝ) :
    direction v (clusterExp J U) =
      fun h => 2 * clusterExp J U h * (direction v (psi J) h - direction v (cutPsi J U) h) := by
  unfold clusterExp
  have hs : ContDiff ℝ ∞ ((fun _ : X → ℝ => (2 : ℂ)) * (psi J - cutPsi J U)) :=
    contDiff_const.mul ((psi_smooth J).sub (cutPsi_smooth J U))
  rw [direction_exp v hs, dir_const_mul v (2 : ℂ) (f := psi J - cutPsi J U) ((psi_smooth J).sub (cutPsi_smooth J U)),
    dir_sub v (psi_smooth J) (cutPsi_smooth J U)]
  funext h
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

private theorem chi_identity (J : Matrix X X ℝ) (x y : X) :
    chi J x y = (fun _ => (pairMoment (ferroLaw ⊤ 1 J 0) x y : ℂ)) -
      direction (basis x) (direction (basis y) (psi J)) +
      direction (basis x) (psi J) * direction (basis y) (psi J) := by
  funext h
  let μ := ferroLaw ⊤ 1 J h
  have instChiIdentityProbability : IsProbabilityMeasure μ := isProbabilityMeasure_ferroLaw_top 1 J h
  have hl (z : X) : MemLp (fun φ : X → ℝ => φ z) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_pi_apply z).aestronglyMeasurable).2 (integrable_ferroLaw_top 1 J h _)
  have hc : cov[fun φ => φ x, fun φ => φ y; ferroLaw ⊤ 1 J h] =
      (∫ φ, φ x * φ y ∂μ) - (∫ φ, φ x ∂μ) * ∫ φ, φ y ∂μ := covariance_eq_sub (hl x) (hl y)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, direction_psi, direction_direction_psi, hc,
    Complex.ofReal_sub, Complex.ofReal_mul, chi, pairMoment]
  linear_combination -(↑(∫ φ, φ x ∂μ) * ↑(∫ φ, φ y ∂μ)) * Complex.I_mul_I

/-- The two cluster identities used by the sign induction. -/
public theorem cluster_derivatives {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) :
    ∃ w : X → X → Finset (Option X) → ℝ, (∀ x y U, 0 ≤ w x y U) ∧
      (∀ x y, direction (basis x) (direction (basis y) (psi J)) =
        fun h => ∑ U, (w x y U : ℂ) * clusterExp J U h) ∧
      ∀ x y z, direction (basis z) (chi J x y) = fun h =>
        (∑ U, (w x z U : ℂ) * clusterExp J U h * direction (basis y) (cutPsi J U) h) +
        ∑ U, (w y z U : ℂ) * clusterExp J U h * direction (basis x) (cutPsi J U) h := by
  classical
  have hh (x y : X) := covariance_as_exp hJ x y
  choose w hw hcov using hh
  refine ⟨w, hw, hcov, fun x y z => ?_⟩
  let D (z : X) (f : (X → ℝ) → ℂ) := direction (basis z) f
  let C (x y : X) := D x (D y (psi J))
  let G (x z y : X) (h : X → ℝ) :=
    ∑ U, (w x z U : ℂ) * clusterExp J U h * D y (cutPsi J U) h
  have hC (a b c : X) (h : X → ℝ) :
      D c (C a b) h = 2 * (C a b h * D c (psi J) h - G a b c h) := by
    change direction (basis c) (direction (basis a) (direction (basis b) (psi J))) h = _
    rw [hcov a b, dir_fin_sum _ (fun U => contDiff_const.mul (clusterExp_smooth J U))]
    have hterm (U : Finset (Option X)) :
        direction (basis c) (fun h => (w a b U : ℂ) * clusterExp J U h) h =
          2 * ((w a b U : ℂ) * clusterExp J U h * D c (psi J) h -
            (w a b U : ℂ) * clusterExp J U h * D c (cutPsi J U) h) := by
      change direction (basis c) ((fun _ => (w a b U : ℂ)) * clusterExp J U) h = _
      rw [dir_const_mul _ _ (clusterExp_smooth J U), dir_clusterExp]
      simp only [Pi.mul_apply, D]
      ring
    simp only [hterm]
    rw [← mul_sum, sum_sub_distrib, ← sum_mul]
    exact congrArg (fun z : ℂ => 2 * (z * D c (psi J) h - G a b c h)) (congrFun (hcov a b) h).symm
  have hcomm (a b : X) {f : (X → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) : D a (D b f) = D b (D a f) :=
    direction_comm _ _ hf
  have hc₁ : D z (C x y) = D y (C x z) := by
    change D z (D x (D y (psi J))) = D y (D x (D z (psi J)))
    rw [hcomm z x (direction_smooth _ (psi_smooth J)), hcomm z y (psi_smooth J),
      hcomm x y (direction_smooth _ (psi_smooth J))]
  have hc₂ : D z (C x y) = D x (C y z) := by
    change D z (D x (D y (psi J))) = D x (D y (D z (psi J)))
    rw [hcomm z x (direction_smooth _ (psi_smooth J)), hcomm z y (psi_smooth J)]
  have hs₁ := direction_smooth (basis x) (direction_smooth (basis y) (psi_smooth J))
  have hs₂ : ContDiff ℝ ∞ (direction (basis x) (psi J) * direction (basis y) (psi J)) :=
    (direction_smooth (basis x) (psi_smooth J)).mul (direction_smooth (basis y) (psi_smooth J))
  have hs₃ : ContDiff ℝ ∞ ((fun _ : X → ℝ => (pairMoment (ferroLaw ⊤ 1 J 0) x y : ℂ)) -
      direction (basis x) (direction (basis y) (psi J))) := contDiff_const.sub hs₁
  rw [chi_identity, direction_add _ hs₃ hs₂, dir_sub _ contDiff_const hs₁,
    direction_const, direction_mul _ (direction_smooth _ (psi_smooth J)) (direction_smooth _ (psi_smooth J))]
  funext h
  change 0 - D z (C x y) h + (C z x h * D y (psi J) h + D x (psi J) h * C z y h) = G x z y h + G y z x h
  have he₁ := hC x z y h
  have he₂ := hC y z x h
  rw [← hc₁] at he₁
  rw [← hc₂] at he₂
  rw [show C z x = C x z from hcomm _ _ (psi_smooth J), show C z y = C y z from hcomm _ _ (psi_smooth J)]
  linear_combination -(1 / 2 : ℂ) * he₁ - (1 / 2 : ℂ) * he₂

end Phi44Eps.Proofs.CumulantSigns
