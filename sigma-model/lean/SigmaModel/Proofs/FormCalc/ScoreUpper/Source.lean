module

public import SigmaModel.Statements.FormCalc.Score
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame

/-!
# Rotation sources for ScoreUpper (L5436–L5440)

The derivative of a rotation has both indices at the same site. The construction
of the ambient rotation form follows this repository's
`SigmaModel/Proofs/FormCalc/Divergence/RotationDivergence.lean`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.ScoreUpperAux

variable {ι : Type} [Fintype ι] {n : ℕ}

private noncomputable def localFormMap (B : Amb n →L[ℝ] Amb n) (x : ι) :
    (ι → Amb n) →L[ℝ] ((ι → Amb n) →L[ℝ] ℝ) :=
  let p : (ι → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj x
  let pullback := (ContinuousLinearMap.compL ℝ (ι → Amb n) (Amb n) ℝ).flip p
  pullback.comp ((innerSL ℝ).comp (B.comp p))

private noncomputable def rotFormMap (a : ι → ℝ) (B : Amb n →L[ℝ] Amb n) :
    (ι → Amb n) →L[ℝ] ((ι → Amb n) [⋀^Fin 1]→L[ℝ] ℝ) :=
  let L := ∑ x, a x • localFormMap B x
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv
  e.toContinuousLinearMap.comp L

private noncomputable def rotForm (a : ι → ℝ) (B : Amb n →L[ℝ] Amb n) : Smooth ℝ ι n 1 :=
  ⟨rotFormMap a B, (rotFormMap a B).contDiff⟩

private theorem rotForm_eval (a : ι → ℝ) (B : Amb n →L[ℝ] Amb n) (u : ι → Amb n)
    (v : Fin 1 → ι → Amb n) :
    rotFormMap a B u v = ∑ x, a x * ⟪B (u x), v 0 x⟫_ℝ := by
  change (∑ x, a x • localFormMap B x) u (v 0) = _
  simp only [_root_.sum_apply]
  rfl

private theorem skew_self (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (u : Amb n) : ⟪Matrix.toEuclideanLin A u, u⟫_ℝ = 0 := by
  have h : ⟪Matrix.toEuclideanLin A u, u⟫_ℝ =
      ⟪u, (Matrix.toEuclideanLin A).adjoint u⟫_ℝ :=
    (LinearMap.adjoint_inner_right _ _ _).symm
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA, map_neg, LinearMap.neg_apply,
    inner_neg_right] at h
  have he := real_inner_comm u (Matrix.toEuclideanLin A u)
  linarith

private theorem rotForm_val (a : ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) :
    (rotForm a (Matrix.toEuclideanLin A).toContinuousLinearMap).val =
      rotArr a (fun _ => A) := by
  classical
  funext q I
  change rotFormMap a _ (ambient q) (fun k => frame q (I k)) = _
  rw [rotForm_eval, Finset.sum_eq_single (I 0).1]
  · simp [frame, ambFrame, tang, ambient, inner_sub_right, real_inner_smul_right,
      skew_self A hA, Bg.FormClasses.inner_basisVec, rotArr, oneArr]
  · intro y _ hy
    simp [frame, ambFrame, Pi.single_eq_of_ne hy]
  · simp

open Classical in
private theorem rotForm_ext (a w : ι → ℝ) (B : Amb n →L[ℝ] Amb n)
    (q : Config ι n) (J : Idx ι n 2) :
    (rotForm a B).ext w q J =
      if (J 0).1 = (J 1).1 then
        w (J 0).1 * a (J 0).1 *
          (⟪B (frame q (J 0) (J 0).1), frame q (J 1) (J 1).1⟫_ℝ -
            ⟪B (frame q (J 1) (J 1).1), frame q (J 0) (J 0).1⟫_ℝ)
      else 0 := by
  classical
  have hd : fderiv ℝ (rotForm a B).toFun (ambient q) = rotFormMap a B :=
    (rotFormMap a B).fderiv
  rw [Smooth.ext, hd, Fin.sum_univ_two]
  simp only [rotForm_eval, Fin.succAbove_zero, show (1 : Fin 2).succAbove (0 : Fin 1) = 0 by decide,
    Fin.succ_zero_eq_one, Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
    RCLike.ofReal_real_eq_id, id_eq]
  rw [Finset.sum_eq_single (J 0).1, Finset.sum_eq_single (J 1).1]
  · split_ifs with h
    · simp [frame, ambFrame, h]
      ring
    · simp [frame, ambFrame, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h)]
  · intro x _ hx
    simp [frame, ambFrame, Pi.single_eq_of_ne hx]
  · simp
  · intro x _ hx
    simp [frame, ambFrame, Pi.single_eq_of_ne hx]
  · simp


private theorem rot_label {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (w a b h : ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (hab : ∀ x, b x = h x * a x) :
    IsLabelMul (fun l => h (l 0)) (cls ν (rotArr a fun _ => A))
      (cls ν (rotArr b fun _ => A)) := by
  let B := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hc (a : ι → ℝ) : IsClass (cls ν (rotArr a fun _ => A)) (rotArr a fun _ => A) := by
    rw [← rotForm_val a A hA]
    exact ((Bg.SmoothFormClass.proof ℝ ι n 1 (rotForm a B) w).2.2 ν).1
  filter_upwards [hc a, hc b] with q hq hq'
  intro I
  change (cls ν (rotArr b fun _ => A)).val q I = h (I 0).1 *
    (cls ν (rotArr a fun _ => A)).val q I
  rw [show (cls ν (rotArr b fun _ => A)).val q = arr (rotArr b (fun _ => A) q) from hq',
    show (cls ν (rotArr a fun _ => A)).val q = arr (rotArr a (fun _ => A) q) from hq]
  simp [arr, rotArr, oneArr, hab, mul_assoc]

private theorem rot_ext_label {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (w a b : ι → ℝ) (B : Amb n →L[ℝ] Amb n) (Φ : (Fin 2 → ι) → ℝ)
    (hab : ∀ x, b x = Φ (fun _ => x) * a x) :
    IsLabelMul Φ (cls ν ((rotForm a B).ext w)) (cls ν ((rotForm b B).ext w)) := by
  classical
  have hc (a : ι → ℝ) := ((Bg.SmoothFormClass.proof ℝ ι n 1 (rotForm a B) w).2.2 ν).2.1
  filter_upwards [hc a, hc b] with q hq hq'
  intro I
  change (cls ν ((rotForm b B).ext w)).val q I =
    Φ (labels I) * (cls ν ((rotForm a B).ext w)).val q I
  rw [show (cls ν ((rotForm b B).ext w)).val q = arr ((rotForm b B).ext w q) from hq',
    show (cls ν ((rotForm a B).ext w)).val q = arr ((rotForm a B).ext w q) from hq]
  change (√((2 : ℕ).factorial : ℝ))⁻¹ * (rotForm b B).ext w q I =
    Φ (labels I) * ((√((2 : ℕ).factorial : ℝ))⁻¹ * (rotForm a B).ext w q I)
  rw [rotForm_ext, rotForm_ext]
  split_ifs with h
  · have he : labels I = fun _ => (I 0).1 := by
      funext k
      fin_cases k <;> simp [labels, h]
    rw [he, hab]
    ring
  · ring

/-- Each rotation field and its exterior derivative, with all the site-label
multipliers for the two trials in L5436–L5440. -/
theorem rotation_graphs {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (w a f : ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    let U := cls ν (rotArr a fun _ => A)
    let V := cls ν (rotArr (fun x => f x * a x) fun _ => A)
    let V₂ := cls ν (rotArr (fun x => f x ^ 2 * a x) fun _ => A)
    ∃ H H₁ H₂ : FormSp ℝ ν 2,
      WithLp.toLp 2 (U, H) ∈ extGraph ℝ ν w 1 ∧
      WithLp.toLp 2 (V, H₁) ∈ extGraph ℝ ν w 1 ∧
      WithLp.toLp 2 (V₂, H₂) ∈ extGraph ℝ ν w 1 ∧
      IsLabelMul (fun l => f (l 0)) U V ∧
      IsLabelMul (fun l => f (l 0)) V V₂ ∧
      IsLabelMul (fun l => f (l 0) ^ 2) U V₂ ∧
      IsLabelMul (fun l => (f (l 0) + f (l 1)) / 2) H H₁ ∧
      IsLabelMul (fun l => (f (l 0) + f (l 1)) / 2) H₁ H₂ ∧
      IsLabelMul (fun l => (f (l 0) ^ 2 + f (l 1) ^ 2) / 2) H H₂ := by
  classical
  dsimp only
  let B := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let r := fun (a : ι → ℝ) => rotForm a B
  have hv (a : ι → ℝ) : (r a).val = rotArr a (fun _ => A) :=
    rotForm_val a A hA
  have hc (a : ι → ℝ) := (Bg.SmoothFormClass.proof ℝ ι n 1 (r a) w).2.2 ν
  refine ⟨cls ν ((r a).ext w), cls ν ((r (fun x => f x * a x)).ext w),
    cls ν ((r (fun x => f x ^ 2 * a x)).ext w), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hv]; exact (hc a).2.2
  · rw [← hv]; exact (hc _).2.2
  · rw [← hv]; exact (hc _).2.2
  · exact rot_label w a _ f A hA fun _ => rfl
  · exact rot_label w _ _ f A hA fun x => by ring
  · exact rot_label w a _ (fun x => f x ^ 2) A hA fun _ => rfl
  · exact rot_ext_label w a _ B _ fun x => by dsimp; ring
  · exact rot_ext_label w _ _ B _ fun x => by dsimp; ring
  · exact rot_ext_label w a _ B _ fun x => by dsimp; ring

end SigmaModel.FormCalc.ScoreUpperAux
