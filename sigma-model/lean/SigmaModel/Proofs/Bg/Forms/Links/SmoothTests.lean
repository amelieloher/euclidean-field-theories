module

public import SigmaModel.Statements.Bg.Forms.Links
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-!
# Smooth test functions and one-forms for `Bg.LinkRelations`

The degree-zero and degree-one conventions for the spherical gradient and exterior derivative
are those of L213–L215 and L224–L231. The degree-one sign follows the test in
the paper.
-/

public section

open ContinuousAlternatingMap (ofSubsingletonLIE constOfIsEmptyLIE)
open scoped InnerProductSpace

namespace SigmaModel.Bg.FormLinks

open FormCalc

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem inner_tang (q : Sph n) (u v : Amb n) :
    ⟪u, tang q v⟫_ℝ = ⟪tang q u, v⟫_ℝ := by
  simp only [tang, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (q : Amb n) u]
  ring

private noncomputable def coefficientMap :
    ((ι → Amb n) →L[ℝ] ℝ) →L[ℝ] (ι → Amb n) := by
  classical
  exact ContinuousLinearMap.pi fun x =>
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        ContinuousLinearMap.apply ℝ ℝ (Pi.single x (basisVec i)))

open Classical in
private theorem coefficientMap_apply (L : (ι → Amb n) →L[ℝ] ℝ) (x : ι) (i : Fin n) :
    coefficientMap L x i = L (Pi.single x (basisVec i)) := by
  rfl

private theorem coefficientMap_pair (L : (ι → Amb n) →L[ℝ] ℝ) (v : ι → Amb n) :
    ∑ x, ⟪coefficientMap L x, v x⟫_ℝ = L v := by
  classical
  have hx (x : ι) : ⟪coefficientMap L x, v x⟫_ℝ = L (Pi.single x (v x)) := by
    calc
      _ = ∑ i, v x i * L (Pi.single x (basisVec i)) := by
        simp [PiLp.inner_apply, RCLike.inner_apply, coefficientMap_apply]
      _ = L (∑ i, v x i • Pi.single x (basisVec i)) := by simp
      _ = _ := by
        let S := LinearMap.single ℝ (fun _ : ι => Amb n) x
        have h (i : Fin n) : v x i • Pi.single x (basisVec i) = S (v x i • basisVec i) :=
          (S.map_smul _ _).symm
        simp only [h, ← map_sum, FormClasses.sum_smul_basisVec]
        rfl
  simp only [hx, ← map_sum]
  congr 1
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    exact Pi.single_eq_of_ne (Ne.symm hy) _
  · simp

private theorem inner_frame_sum (a : ι → Amb n) (q : Config ι n) (c : ι × Fin n) :
    ∑ x, ⟪a x, frame q c x⟫_ℝ = ⟪a c.1, tang (q c.1) (basisVec c.2)⟫_ℝ := by
  classical
  rw [Finset.sum_eq_single c.1]
  · simp [frame, ambFrame, ambient]
  · intro x _ hx
    simp [frame, ambFrame, Pi.single_eq_of_ne hx]
  · simp

private noncomputable def linearOne :
    (ι → Amb n) →L[ℝ] ((ι → Amb n) →L[ℝ] ℝ) :=
  ∑ x, (((ContinuousLinearMap.compL ℝ (ι → Amb n) (Amb n) ℝ).flip
    (ContinuousLinearMap.proj x)).comp (innerSL ℝ)).comp (ContinuousLinearMap.proj x)

private theorem linearOne_apply (a v : ι → Amb n) :
    linearOne a v = ∑ x, ⟪a x, v x⟫_ℝ := by
  simp only [linearOne, _root_.sum_apply]
  rfl

private noncomputable def oneAlternating :
    (ι → Amb n) →L[ℝ] ((ι → Amb n) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp linearOne

private theorem oneAlternating_apply (a : ι → Amb n) (v : Fin 1 → ι → Amb n) :
    oneAlternating a v = ∑ x, ⟪a x, v 0 x⟫_ℝ :=
  linearOne_apply a (v 0)

/-- Regard a smooth coefficient field as a smooth alternating form of degree one. -/
noncomputable def smoothOne (a : SmoothForm ι n) : Smooth ℝ ι n 1 :=
  let L := oneAlternating (ι := ι) (n := n)
  ⟨L ∘ a.toFun, L.contDiff.comp a.smooth⟩

private theorem smooth_eq {p : ℕ} {a b : Smooth ℝ ι n p} (h : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Every smooth real form of degree one comes from a smooth coefficient field. -/
theorem smoothOne_surjective : Function.Surjective (smoothOne (ι := ι) (n := n)) := by
  intro b
  let L : ((ι → Amb n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ((ι → Amb n) →L[ℝ] ℝ) :=
    (ofSubsingletonLIE (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := coefficientMap (ι := ι) (n := n)
  let a : SmoothForm ι n := ⟨(C.comp L) ∘ b.toFun, (C.comp L).contDiff.comp b.smooth⟩
  refine ⟨a, ?_⟩
  have h : (smoothOne a).toFun = b.toFun := by
    funext u
    ext v
    change (ofSubsingletonLIE (0 : Fin 1) (linearOne (coefficientMap (L (b.toFun u))))) v = _
    have hp : linearOne (coefficientMap (L (b.toFun u))) = L (b.toFun u) := by
      ext w
      exact (linearOne_apply _ w).trans (coefficientMap_pair _ w)
    rw [hp]
    exact congrArg (fun A : (ι → Amb n) [⋀^Fin 1]→L[ℝ] ℝ => A v)
      ((ofSubsingletonLIE (0 : Fin 1)).apply_symm_apply (b.toFun u))
  exact smooth_eq h

theorem smoothOne_val (a : SmoothForm ι n) :
    (smoothOne a).val = fun q => oneArr fun x i => a.val q x i := by
  funext q I
  change oneAlternating (a.toFun (ambient q)) (fun k => frame q (I k)) = _
  rw [oneAlternating_apply, inner_frame_sum, inner_tang, FormClasses.inner_basisVec]
  rfl

theorem smoothOne_ext (a : SmoothForm ι n) :
    (smoothOne a).ext (fun _ => 1) = fun q => twoArr (a.ext q) := by
  classical
  funext q J
  have hd (v : ι → Amb n) :
      fderiv ℝ (smoothOne a).toFun (ambient q) v =
        oneAlternating (fderiv ℝ a.toFun (ambient q) v) := by
    have h := (oneAlternating.hasFDerivAt.comp (ambient q)
      (a.smooth.differentiable (by simp) (ambient q)).hasFDerivAt).fderiv
    exact congrArg (fun L => L v) h
  rw [Smooth.ext, Fin.sum_univ_two]
  simp only [hd, oneAlternating_apply, inner_frame_sum]
  simp only [twoArr, SmoothForm.ext]
  simp
  rfl

private noncomputable def zeroEquiv :
    ℝ ≃L[ℝ] ((ι → Amb n) [⋀^Fin 0]→L[ℝ] ℝ) :=
  (constOfIsEmptyLIE ℝ (ι → Amb n) ℝ (Fin 0)).toContinuousLinearEquiv

/-- Regard an ambient test function as a smooth form of degree zero. -/
noncomputable def smoothZero (g : SmoothFun ι n) : Smooth ℝ ι n 0 :=
  let L := (zeroEquiv (ι := ι) (n := n)).toContinuousLinearMap
  ⟨L ∘ g.toFun, L.contDiff.comp g.smooth⟩

theorem smoothZero_surjective : Function.Surjective (smoothZero (ι := ι) (n := n)) := by
  intro b
  let L := (zeroEquiv (ι := ι) (n := n)).symm.toContinuousLinearMap
  let g : SmoothFun ι n := ⟨L ∘ b.toFun, L.contDiff.comp b.smooth⟩
  exact ⟨g, smooth_eq (funext fun u => zeroEquiv.apply_symm_apply (b.toFun u))⟩

theorem smoothZero_val (g : SmoothFun ι n) :
    (smoothZero g).val = fun q => funArr (g.toFun (ambient q)) := by
  funext q I
  rfl

theorem smoothZero_ext (g : SmoothFun ι n) :
    (smoothZero g).ext (fun _ => 1) = fun q => oneArr fun x i => g.grad q x i := by
  classical
  funext q J
  have hd (v : ι → Amb n) :
      fderiv ℝ (smoothZero g).toFun (ambient q) v =
        zeroEquiv (fderiv ℝ g.toFun (ambient q) v) := by
    let L := (zeroEquiv (ι := ι) (n := n)).toContinuousLinearMap
    have h := (L.hasFDerivAt.comp (ambient q)
      (g.smooth.differentiable (by simp) (ambient q)).hasFDerivAt).fderiv
    exact congrArg (fun L => L v) h
  rw [Smooth.ext, Fin.sum_univ_one, hd]
  norm_num
  change fderiv ℝ g.toFun (ambient q) (frame q (J 0)) = _
  rw [← coefficientMap_pair, inner_frame_sum, inner_tang, FormClasses.inner_basisVec]
  rfl

end SigmaModel.Bg.FormLinks
