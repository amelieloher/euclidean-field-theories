module

public import SigmaModel.Defs.Screen.Analytic
import SigmaModel.Proofs.Bg.Forms.Links.SmoothTests

/-!
# Rotation sources for ScreenBallEnergy (L5773–L5776 and L5804)

A partial rotation is a smooth one-form with labels and dependence in its support.
Its square-integrable class is additive in the site amplitudes.
-/

public section

namespace SigmaModel.ScreenBallEnergy

open MeasureTheory FormCalc
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem rotation_orthogonal (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (u : Amb n) : ⟪u, Matrix.toEuclideanLin A u⟫_ℝ = 0 := by
  have h : ⟪Matrix.toEuclideanLin A u, u⟫_ℝ =
      ⟪u, (Matrix.toEuclideanLin A).adjoint u⟫_ℝ :=
    (LinearMap.adjoint_inner_right _ _ _).symm
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA, map_neg, LinearMap.neg_apply,
    inner_neg_right] at h
  have he : ⟪u, Matrix.toEuclideanLin A u⟫_ℝ = ⟪Matrix.toEuclideanLin A u, u⟫_ℝ :=
    real_inner_comm _ _
  linarith only [h, he]

/-- The ambient linear coefficient field of a partial rotation. -/
theorem exists_smooth_rotation (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (f : ι → ℝ) : ∃ V : Smooth ℝ ι n 1, V.val = rotArr f (fun _ => A) := by
  let L : (ι → Amb n) →L[ℝ] (ι → Amb n) :=
    ContinuousLinearMap.pi fun x => f x •
      ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp (ContinuousLinearMap.proj x))
  let V : SmoothForm ι n := ⟨L, L.contDiff⟩
  refine ⟨Bg.FormLinks.smoothOne V, ?_⟩
  rw [Bg.FormLinks.smoothOne_val]
  funext q I
  have h : ⟪(q (I 0).1 : Amb n), f (I 0).1 • Matrix.toEuclideanLin A (q (I 0).1)⟫_ℝ = 0 := by
    simp [real_inner_smul_right, rotation_orthogonal A hA]
  simp [oneArr, SmoothForm.val, V, L, ambient, tang, h, rotArr]

omit [Fintype ι] in
/-- The components of a rotation depend continuously on the spins. -/
theorem continuous_rotation (A : Matrix (Fin n) (Fin n) ℝ) (f : ι → ℝ) :
    Continuous (rotArr f (fun _ => A) : Config ι n → Idx ι n 1 → ℝ) := by
  apply continuous_pi
  intro I
  change Continuous fun q : Config ι n =>
    f (I 0).1 * Matrix.toEuclideanLin A (q (I 0).1 : Amb n) (I 0).2
  have hc : Continuous fun u : Amb n => u (I 0).2 := PiLp.continuous_apply 2 _ _
  have hA : Continuous (Matrix.toEuclideanLin A : Amb n → Amb n) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  exact continuous_const.mul
    (hc.comp (hA.comp (continuous_subtype_val.comp (continuous_apply (I 0).1))))

/-- A continuous component field gives a continuous Euclidean array. -/
theorem continuous_form_array {p : ℕ} {W : Config ι n → Idx ι n p → ℝ}
    (hW : Continuous W) : Continuous fun q => arr (W q) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun I => continuous_const.mul ((continuous_apply I).comp hW)

private theorem continuous_cls_add {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    {W W' : Config ι n → Idx ι n 1 → ℝ} (hW : Continuous W) (hW' : Continuous W') :
    cls ν (W + W') = cls ν W + cls ν W' := by
  have h := (continuous_form_array hW).memLp_of_hasCompactSupport (μ := ν) (p := 2)
    (HasCompactSupport.of_compactSpace _)
  have h' := (continuous_form_array hW').memLp_of_hasCompactSupport (μ := ν) (p := 2)
    (HasCompactSupport.of_compactSpace _)
  have he : (fun q => arr ((W + W') q)) = (fun q => arr (W q)) + fun q => arr (W' q) := by
    funext q
    apply PiLp.ext
    intro I
    simp [arr, mul_add]
  have hs : MemLp (fun q => arr ((W + W') q)) 2 ν := he.symm ▸ h.add h'
  have h_toLp : hs.toLp _ = (h.add h').toLp _ := by
    apply Lp.ext
    filter_upwards [hs.coeFn_toLp, (h.add h').coeFn_toLp] with q hq hq'
    exact hq.trans ((congrFun he q).trans hq'.symm)
  simp only [cls, dite_eq_left hs, dite_eq_left h, dite_eq_left h']
  rw [h_toLp, MemLp.toLp_add, map_add]

private theorem cls_zero {ν : Measure (Config ι n)} :
    cls ν (0 : Config ι n → Idx ι n 1 → ℝ) = 0 := by
  have he : (fun q : Config ι n => arr (0 : Idx ι n 1 → ℝ)) = 0 := by
    funext q
    apply PiLp.ext
    simp [arr]
  simp [cls, he]

/-- Finite sums of continuous sources commute with taking their form classes. -/
theorem continuous_cls_sum {κ : Type} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (S : Finset κ) (W : κ → Config ι n → Idx ι n 1 → ℝ) (hW : ∀ k, Continuous (W k)) :
    cls ν (∑ k ∈ S, W k) = ∑ k ∈ S, cls ν (W k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cls_zero]
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    have hc : Continuous (∑ l ∈ S, W l) := by
      change Continuous fun q => (∑ l ∈ S, W l) q
      simpa only [Finset.sum_apply] using continuous_finsetSum S (fun l _ => hW l)
    rw [continuous_cls_add (hW k) hc, ih]

end SigmaModel.ScreenBallEnergy
