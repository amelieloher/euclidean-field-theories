module

public import SigmaModel.Statements.Model.Literal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Abel

/-! AffineJetSmooth. A rank-two rotation realizes the affine tilt through alignment
(L1072–L1079). -/

public section

open scoped Matrix

namespace SigmaModel

variable {n : ℕ}

section RotationExponential
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem exp_mul_on_rotation_plane {J E V : Matrix (Fin n) (Fin n) ℝ} (h1 : J * E = V)
    (h2 : J * V = -E) (s : ℝ) :
    NormedSpace.exp (s • J) * E = Real.cos s • E + Real.sin s • V := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => NormedSpace.exp (t • (-J)) * (Real.cos t • E + Real.sin t • V)) 0 t := by
    intro t
    have e1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-J) t
    have e2 := ((Real.hasDerivAt_cos t).smul_const E).add ((Real.hasDerivAt_sin t).smul_const V)
    refine (e1.mul e2).congr_deriv ?_
    rw [mul_assoc, ← mul_add]
    have : -J * (Real.cos t • E + Real.sin t • V) + (-Real.sin t • E + Real.cos t • V) = 0 := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, neg_mul, neg_mul, h1, h2]
      simp only [smul_neg, neg_neg, neg_smul]; abel
    exact (congrArg (NormedSpace.exp (t • -J) * ·) this).trans (mul_zero _)
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simp only [zero_smul, NormedSpace.exp_zero, Real.cos_zero, Real.sin_zero,
    one_smul, add_zero, one_mul] at hc
  rw [smul_neg] at hc
  have h3 : NormedSpace.exp (s • J) * NormedSpace.exp (-(s • J)) = 1 := by
    rw [Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  rw [← one_mul (Real.cos s • E + Real.sin s • V), ← h3, mul_assoc, hc]
end RotationExponential

/-- the generator of the rotation from `e` to `v` -/
private def tiltGenerator (e v : Amb n) : Skew n :=
  ⟨Matrix.vecMulVec v.ofLp e.ofLp - Matrix.vecMulVec e.ofLp v.ofLp, by
    rw [skewAdjoint.submodule, Submodule.mem_mk]
    change _ ∈ skewAdjoint _
    rw [skewAdjoint.mem_iff, star_sub, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_vecMulVec, Matrix.conjTranspose_vecMulVec]
    simp⟩

private theorem dotProduct_eq_inner (e v : Amb n) : e.ofLp ⬝ᵥ v.ofLp = inner ℝ e v := by
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]

/-- the tilt is the rotation by the exponential -/
private theorem skewRot_tilt_zero {e v : Amb n} (h : IsFrame e v) (s : ℝ) :
    skewRot (s • tiltGenerator e v) (tilt h 0) = tilt h s := by
  apply Subtype.ext
  have ee : e.ofLp ⬝ᵥ e.ofLp = 1 := by
    rw [dotProduct_eq_inner, real_inner_self_eq_norm_sq, h.norm_e]
    norm_num
  have vv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_eq_inner, real_inner_self_eq_norm_sq, h.norm_v]
    norm_num
  have ev : e.ofLp ⬝ᵥ v.ofLp = 0 := by rw [dotProduct_eq_inner, h.orth]
  have ve : v.ofLp ⬝ᵥ e.ofLp = 0 := by rw [dotProduct_comm, ev]
  have key := exp_mul_on_rotation_plane (J := (tiltGenerator e v : Matrix (Fin n) (Fin n) ℝ))
    (E := Matrix.vecMulVec e.ofLp (fun _ => 1))
    (V := Matrix.vecMulVec v.ofLp (fun _ => 1)) (by
      rw [Matrix.mul_vecMulVec]; congr 1
      simp [tiltGenerator, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, ee, ve]) (by
      rw [Matrix.mul_vecMulVec, ← Matrix.neg_vecMulVec]; congr 1
      simp [tiltGenerator, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, vv, ev]) s
  have h0 : (tilt h 0 : Amb n) = e := by simp [tilt]
  change Matrix.toEuclideanLin
    (NormedSpace.exp ((s • tiltGenerator e v : Skew n) : Matrix (Fin n) (Fin n) ℝ))
    (tilt h 0 : Amb n) = _
  rw [h0]
  ext i
  have k2 := congrFun (congrFun key i) i
  rw [Matrix.mul_vecMulVec] at k2
  simp only [Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, mul_one,
    smul_eq_mul] at k2
  simpa [tilt, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using k2

/-- The regularity field gives eight derivatives along the affine family. -/
private theorem affine_contDiffAt_eight {F : SmoothFamily n 0} {M : ℕ} {u s δ : ℝ} (hu : 0 < u)
    (hF : F.IsRegular M u s δ) (o : Site 0 0)
    (P : Finset (Site 0 0)) (X : Finset (Bond 0)) {e v : Amb n} (h : IsFrame e v) :
    ContDiffAt ℝ 8 (fun t : ℝ =>
      F o P X fun x => tilt h (t * (coordInt x.1 - coordInt o.1 : ℤ))) 0 := by
  let A : Fin 1 → Site 0 0 → Skew n :=
    fun _ x => ((coordInt x.1 - coordInt o.1 : ℤ) : ℝ) • tiltGenerator e v
  have h1 := hF.smooth o P X (fun _ => tilt h 0) (fun e _ => by simp [bondDiff, hu]) 1 A
  have h2 : ContDiffAt ℝ 8 (fun t : ℝ => (fun _ : Fin 1 => t)) 0 :=
    (contDiff_pi.mpr fun _ => contDiff_id).contDiffAt
  have h3 := ContDiffAt.comp (0 : ℝ)
    (g := fun z : Fin 1 → ℝ => F o P X (rotateBy A z fun _ => tilt h 0)) h1 h2
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp]
  congr 1
  funext x
  simp only [rotateBy, A, Finset.univ_unique, Finset.sum_singleton]
  rw [smul_smul, skewRot_tilt_zero]

theorem AffineJetSmooth.proof : AffineJetSmooth.Stmt :=
  fun _ _ _ _ _ _ hu hF o P X _ _ h => (affine_contDiffAt_eight hu hF o P X h).of_le (by norm_num)

end SigmaModel
