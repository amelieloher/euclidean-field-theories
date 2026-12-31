module

public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Arrays
public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit

/-! `Bg.FormPullback`: rotation pullback on the closed exterior graph (L208, L228–L231, L5735). -/

public section

open MeasureTheory SigmaModel.FormCalc ContinuousAlternatingMap
open scoped InnerProductSpace Matrix

namespace SigmaModel.Bg
namespace FormPullback

noncomputable section

open HaarAverage (Rotation rotate rotate_val rotation_mul_apply rotation_inv_val)

variable {ι : Type*} [Fintype ι] {n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

private theorem block_unitary [DecidableEq ι] (g : ι → Rotation n) :
    ∀ (a b : ι × Fin n),
      (∑ c : ι × Fin n,
        (if c.1 = a.1 then (g c.1).1 a.2 c.2 else 0) *
        (if c.1 = b.1 then (g c.1).1 b.2 c.2 else 0)) =
          if a = b then 1 else 0 := by
  intro a b
  rw [Fintype.sum_prod_type]
  by_cases h : a.1 = b.1
  · have hg := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (g a.1).2).1
    have hij := congrFun (congrFun hg a.2) b.2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    rw [Finset.sum_eq_single a.1]
    · simpa [← h, Prod.ext_iff] using hij
    · intro x _ hx
      simp [hx]
    · simp
  · refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun i _ => ?_).trans ?_
    · by_cases hx : x = a.1
      · simp [hx, h]
      · simp [hx]
    · simp [Prod.ext_iff, h]

private def slotMatrix [DecidableEq ι] (g : ι → Rotation n) :
    Matrix (ι × Fin n) (ι × Fin n) ℝ :=
  fun a b => if a.1 = b.1 then (g a.1).1 b.2 a.2 else 0

private def tensorMatrix {A : Type*} (B : Matrix A A ℝ) (p : ℕ) :
    Matrix (Fin p → A) (Fin p → A) ℝ :=
  fun I J => ∏ k, B (I k) (J k)

private theorem tensorMatrix_mul {A : Type*} [Fintype A] (B C : Matrix A A ℝ) (p : ℕ) :
    tensorMatrix B p * tensorMatrix C p = tensorMatrix (B * C) p := by
  ext I J
  simp only [Matrix.mul_apply, tensorMatrix, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem tensorMatrix_one {A : Type*} [DecidableEq A] (p : ℕ) :
    tensorMatrix (1 : Matrix A A ℝ) p = 1 := by
  ext I J
  simp only [tensorMatrix, Matrix.one_apply, Finset.prod_ite_zero, Finset.mem_univ, true_implies,
    Finset.prod_const_one, funext_iff]

private theorem slotMatrix_orthogonal [DecidableEq ι] (g : ι → Rotation n) :
    (slotMatrix g)ᵀ * slotMatrix g = 1 := by
  ext a b
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, slotMatrix] using
    block_unitary g a b

omit [Fintype ι] in
private theorem slotMatrix_inv [DecidableEq ι] (g : ι → Rotation n) :
    slotMatrix (fun x => (g x)⁻¹) = (slotMatrix g)ᵀ := by
  ext a b
  by_cases h : a.1 = b.1
  · simp [slotMatrix, rotation_inv_val, h]
  · simp [slotMatrix, h, Ne.symm h]


private theorem matrix_norm {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A 𝕜) (hM : Mᴴ * M = 1) (v : EuclideanSpace 𝕜 A) :
    ‖Matrix.toEuclideanLin M v‖ = ‖v‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map _).2 _ v
  intro x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change inner 𝕜 x ((Matrix.toEuclideanLin Mᴴ ∘ₗ Matrix.toEuclideanLin M) y) = _
  rw [← Matrix.toLpLin_mul_same, hM, Matrix.toLpLin_one, LinearMap.id_apply]

open Classical in
private def arrayMatrix (g : ι → Rotation n) (p : ℕ) : Matrix (Idx ι n p) (Idx ι n p) ℝ :=
  tensorMatrix (slotMatrix g) p

omit [Fintype ι] in
private theorem arrayMatrix_inv (g : ι → Rotation n) :
    arrayMatrix (fun x => (g x)⁻¹) p = (arrayMatrix g p)ᵀ := by
  classical
  simp only [arrayMatrix, slotMatrix_inv]
  rfl

open Classical in
private theorem arrayMatrix_orthogonal (g : ι → Rotation n) :
    (arrayMatrix g p)ᵀ * arrayMatrix g p = 1 := by
  classical
  rw [← arrayMatrix_inv, arrayMatrix, arrayMatrix, tensorMatrix_mul, slotMatrix_inv,
    slotMatrix_orthogonal, tensorMatrix_one]

private def arrayMap (g : ι → Rotation n) (p : ℕ) : Arr 𝕜 ι n p →ₗ[𝕜] Arr 𝕜 ι n p := by
  classical
  exact Matrix.toEuclideanLin ((arrayMatrix g p).map (algebraMap ℝ 𝕜))

private theorem arrayMap_norm (g : ι → Rotation n) (v : Arr 𝕜 ι n p) :
    ‖arrayMap g p v‖ = ‖v‖ := by
  classical
  apply matrix_norm
  have h : ((arrayMatrix g p).map (algebraMap ℝ 𝕜))ᴴ =
      ((arrayMatrix g p)ᵀ).map (algebraMap ℝ 𝕜) := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def]
  rw [h, ← Matrix.map_mul, arrayMatrix_orthogonal, Matrix.map_one]
  · exact map_zero _
  · exact map_one _

private theorem arrayMap_inv (g : ι → Rotation n) (v : Arr 𝕜 ι n p) :
    arrayMap (fun x => (g x)⁻¹) p (arrayMap g p v) = v := by
  classical
  change ((arrayMap (fun x => (g x)⁻¹) p).comp (arrayMap g p)) v = v
  rw [arrayMap, arrayMap, ← Matrix.toLpLin_mul_same, ← Matrix.map_mul, arrayMatrix_inv,
    arrayMatrix_orthogonal, Matrix.map_one]
  · rw [Matrix.toLpLin_one, LinearMap.id_apply]
  · exact map_zero _
  · exact map_one _

private theorem arrayMap_apply (g : ι → Rotation n) (v : Arr 𝕜 ι n p) :
    arrayMap g p v = pullArr (fun x => (g x).1) v := by
  classical
  apply PiLp.ext
  intro I
  change (∑ J : Idx ι n p, ((arrayMatrix g p I J : ℝ) : 𝕜) * v J) = _
  let e : Idx ι n p ≃ (Fin p → ι) × (Fin p → Fin n) :=
    ⟨fun J => (fun k => (J k).1, fun k => (J k).2),
      fun J k => (J.1 k, J.2 k), fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  change (∑ X : Fin p → ι, ∑ Y : Fin p → Fin n,
    ((∏ k, if (I k).1 = X k then (g (I k).1).1 (Y k) (I k).2 else 0 : ℝ) : 𝕜) *
      v (fun k => (X k, Y k))) = _
  simp only [Finset.prod_ite_zero, Finset.mem_univ, true_implies]
  simp only [← funext_iff]
  rw [Finset.sum_eq_single (fun k => (I k).1)]
  · simp only [ite_true, pullArr, PiLp.toLp_apply]
  · intro X _ hX
    simp [Ne.symm hX]
  · simp

private abbrev area (ι : Type*) [Fintype ι] (n : ℕ) : Measure (Config ι n) :=
  expLaw (n := n) (fun _ : ι → Amb n => 0)

private def act (g : ι → Rotation n) (q : Config ι n) : Config ι n := fun x => rotate (g x) (q x)

omit [Fintype ι] in
private theorem act_inv (g : ι → Rotation n) (q : Config ι n) :
    act (fun x => (g x)⁻¹) (act g q) = q := by
  funext x
  change rotate (g x)⁻¹ (rotate (g x) (q x)) = q x
  rw [← HaarAverage.rotate_mul, inv_mul_cancel]
  apply Subtype.ext
  change Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) (q x) = _
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

private def spinIso (g : Rotation n) : Amb n ≃ₗᵢ[ℝ] Amb n := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1
  let f : Amb n →ₗᵢ[ℝ] Amb n :=
    ⟨Matrix.toEuclideanLin g.1,
      matrix_norm g.1 (by rwa [Matrix.conjTranspose_eq_transpose_of_trivial])⟩
  exact LinearIsometryEquiv.ofSurjective f (LinearMap.injective_iff_surjective.1 f.injective)

private theorem act_preserving (g : ι → Rotation n) :
    MeasurePreserving (act g) (area ι n) (area ι n) := by
  have harea : area ι n = productUnif ι n := by
    simp [area, expLaw]
  rw [harea]
  have hact : act g = siteRot (fun x => spinIso (g x)) := by
    funext q x
    apply Subtype.ext
    rfl
  rw [hact]
  exact ProductRotation.proof n (fun x => spinIso (g x))

private abbrev FormL2 (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Fintype ι] (n p : ℕ) :=
  Lp (Arr 𝕜 ι n p) 2 (area ι n)

private def pullLp (g : ι → Rotation n) (p : ℕ) : FormL2 𝕜 ι n p →ₗ[𝕜] FormL2 𝕜 ι n p :=
  ((arrayMap (𝕜 := 𝕜) g p).toContinuousLinearMap.compLpₗ 2 (area ι n)).comp
    (Lp.compMeasurePreservingₗ (E := Arr 𝕜 ι n p) 𝕜 (act g) (act_preserving g))

private theorem pullLp_ae (g : ι → Rotation n) (V : FormL2 𝕜 ι n p) :
    pullLp g p V =ᵐ[area ι n] fun q => arrayMap g p (V (act g q)) := by
  filter_upwards [(arrayMap (𝕜 := 𝕜) g p).toContinuousLinearMap.coeFn_compLp
    (Lp.compMeasurePreserving (act g) (act_preserving g) V),
    Lp.coeFn_compMeasurePreserving V (act_preserving g)] with q h₁ h₂
  change (pullLp g p V) q = arrayMap g p
    ((Lp.compMeasurePreserving (act g) (act_preserving g) V) q) at h₁
  exact h₁.trans (congrArg (arrayMap g p) h₂)

private theorem pullLp_norm (g : ι → Rotation n) (V : FormL2 𝕜 ι n p) :
    ‖pullLp g p V‖ = ‖V‖ := by
  let W := Lp.compMeasurePreserving (act g) (act_preserving g) V
  rw [← Lp.norm_compMeasurePreserving V (act_preserving g)]
  change ‖pullLp g p V‖ = ‖W‖
  simp only [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable W)
  filter_upwards [pullLp_ae g V, Lp.coeFn_compMeasurePreserving V (act_preserving g)]
    with q h₁ h₂
  rw [h₁, arrayMap_norm]
  exact congrArg norm h₂.symm

private def pullForm (g : ι → Rotation n) (p : ℕ) :
    FormSp 𝕜 (area ι n) p →ₗᵢ[𝕜] FormSp 𝕜 (area ι n) p where
  toLinearMap := ((pullLp g p).comp (formSpace 𝕜 (area ι n) p).subtype).codRestrict
    (formSpace 𝕜 (area ι n) p) (fun V => by
      have hV : ∀ᵐ q ∂area ι n, (V : FormL2 𝕜 ι n p) q ∈ fibre 𝕜 q p := V.2
      filter_upwards [pullLp_ae g (V : FormL2 𝕜 ι n p),
        (act_preserving g).quasiMeasurePreserving.tendsto_ae.eventually hV] with q h₁ h₂
      change (pullLp g p (V : FormL2 𝕜 ι n p)) q ∈ fibre 𝕜 q p
      rw [h₁, arrayMap_apply]
      exact HaarAverage.pullArr_mem_fibre _ q (act g q) (fun x => (rotate_val _ _).symm) _ h₂)
  norm_map' V := pullLp_norm g (V : FormL2 𝕜 ι n p)

private theorem pullForm_ae (g : ι → Rotation n) (V : FormSp 𝕜 (area ι n) p) :
    (pullForm g p V : Config ι n → Arr 𝕜 ι n p) =ᵐ[area ι n]
      fun q => arrayMap g p ((V : Config ι n → Arr 𝕜 ι n p) (act g q)) :=
  pullLp_ae g (V : FormL2 𝕜 ι n p)

private theorem pullForm_inv (g : ι → Rotation n) (V : FormSp 𝕜 (area ι n) p) :
    pullForm (fun x => (g x)⁻¹) p (pullForm g p V) = V := by
  let g' := fun x => (g x)⁻¹
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [pullForm_ae g' (pullForm g p V),
    (pullForm_ae g V).comp_tendsto (act_preserving g').quasiMeasurePreserving.tendsto_ae]
    with q h₁ h₂
  change ((pullForm g' p (pullForm g p V) : FormL2 𝕜 ι n p) q) =
    (V : FormL2 𝕜 ι n p) q
  rw [h₁]
  simp only [Function.comp_apply] at h₂
  rw [h₂, arrayMap_inv]
  have hq : act g (act g' q) = q := by simpa [g'] using act_inv g' q
  rw [hq]

private def pullEquiv (g : ι → Rotation n) (p : ℕ) :
    FormSp 𝕜 (area ι n) p ≃ₗᵢ[𝕜] FormSp 𝕜 (area ι n) p :=
  LinearIsometryEquiv.ofSurjective (pullForm g p) fun V =>
    ⟨pullForm (fun x => (g x)⁻¹) p V, by
      simpa only [inv_inv] using pullForm_inv (fun x => (g x)⁻¹) V⟩

private abbrev Ambient (ι : Type*) (n : ℕ) := ι → Amb n

private def ambientAct (g : ι → Rotation n) : Ambient ι n →L[ℝ] Ambient ι n :=
  ContinuousLinearMap.pi fun x =>
    (spinIso (g x)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj x)

omit [Fintype ι] in
private theorem ambientAct_speed (g : ι → Rotation n) (w : ι → ℝ) (v : Ambient ι n) :
    ambientAct g (speedMap w v) = speedMap w (ambientAct g v) := by
  funext x
  change spinIso (g x) (w x • v x) = w x • spinIso (g x) (v x)
  exact map_smul _ _ _

private def smoothPull (g : ι → Rotation n) (a : Smooth 𝕜 ι n p) : Smooth 𝕜 ι n p where
  toFun u := (a.toFun (ambientAct g u)).compContinuousLinearMap (ambientAct g)
  smooth := (compContinuousLinearMapCLM (F := 𝕜) (ι := Fin p) (ambientAct g)).contDiff.comp
    (a.smooth.comp (ambientAct g).contDiff)

private theorem smoothPull_fderiv (g : ι → Rotation n) (a : Smooth 𝕜 ι n p)
    (u v : Ambient ι n) (vs : Fin p → Ambient ι n) :
    fderiv ℝ (smoothPull g a).toFun u v vs =
      fderiv ℝ a.toFun (ambientAct g u) (ambientAct g v) (fun k => ambientAct g (vs k)) := by
  let A := ambientAct g
  let C := compContinuousLinearMapCLM (F := 𝕜) (ι := Fin p) A
  have ha := (a.smooth.differentiable (by simp)) (A u)
  have h := (C.hasFDerivAt.comp u (ha.hasFDerivAt.comp u A.hasFDerivAt)).fderiv
  exact congrArg (fun D => D v vs) h

private theorem smoothPull_d (g : ι → Rotation n) (w : ι → ℝ) (a : Smooth 𝕜 ι n p) :
    ((smoothPull g a).d w).toFun = (smoothPull g (a.d w)).toFun := by
  funext u
  ext vs
  change (alternatizeUncurryFin ((fderiv ℝ (smoothPull g a).toFun u).comp (speedMap w))) vs =
    (alternatizeUncurryFin ((fderiv ℝ a.toFun (ambientAct g u)).comp (speedMap w)))
      (fun k => ambientAct g (vs k))
  simp only [alternatizeUncurryFin_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smoothPull_fderiv, ambientAct_speed]
  rfl

open Classical in
private def frameMap (q : Config ι n) (x : ι) : Amb n →L[ℝ] Ambient ι n :=
  (ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x).comp
    (ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ (q x : Amb n)).smulRight (q x : Amb n))

open Classical in
omit [Fintype ι] in
private theorem frameMap_apply (q : Config ι n) (x : ι) (v : Amb n) :
    frameMap q x v = Pi.single x (tang (q x : Amb n) v) := by
  classical
  simp only [frameMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    _root_.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, tang]

private theorem spin_basis_expand (g : Rotation n) (i : Fin n) :
    (∑ j, g.1 j i • basisVec j) = spinIso g (basisVec i) := by
  have hj (j : Fin n) : spinIso g (basisVec i) j = g.1 j i := by
    change (Matrix.mulVec g.1 (Pi.single i 1)) j = _
    rw [Matrix.mulVec_single_one]
    rfl
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr (spinIso g (basisVec i))
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  change (∑ j, spinIso g (basisVec i) j • basisVec j) = _ at h
  simpa only [hj] using h

omit [Fintype ι] in
private theorem ambientAct_frame (g : ι → Rotation n) (q : Config ι n) (x : ι) (i : Fin n) :
    ambientAct g (frame q (x, i)) = ∑ j, (g x).1 j i • frame (act g q) (x, j) := by
  classical
  calc
    _ = frameMap (act g q) x (spinIso (g x) (basisVec i)) := by
      rw [frameMap_apply]
      funext y
      change spinIso (g y) ((Pi.single x (tang (q x : Amb n) (basisVec i)) : Ambient ι n) y) =
        (Pi.single x (tang (spinIso (g x) (q x : Amb n)) (spinIso (g x) (basisVec i))) :
          Ambient ι n) y
      by_cases h : y = x
      · subst y
        simp only [Pi.single_eq_same, tang, map_sub, map_smul, LinearIsometryEquiv.inner_map_map]
      · simp [Pi.single_eq_of_ne h]
    _ = _ := by
      rw [← spin_basis_expand, _root_.map_sum]
      simp only [map_smul, frameMap_apply, frame, ambFrame, ambient]

private theorem smoothPull_val (g : ι → Rotation n) (a : Smooth 𝕜 ι n p) (q : Config ι n) :
    arr ((smoothPull g a).val q) =
      pullArr (fun x => (g x).1) (arr (a.val (act g q))) := by
  apply PiLp.ext
  intro I
  change _ * a.toFun (ambient (act g q)) (fun k => ambientAct g (frame q (I k))) =
    ∑ J : Fin p → Fin n, _ *
      (_ * a.toFun (ambient (act g q)) (fun k => frame (act g q) ((I k).1, J k)))
  have hf (k : Fin p) := ambientAct_frame g q (I k).1 (I k).2
  simp only [Prod.mk.eta] at hf
  simp only [hf, ContinuousAlternatingMap.map_sum, ContinuousAlternatingMap.map_smul_univ,
    RCLike.real_smul_eq_coe_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem smoothPull_ext (g : ι → Rotation n) (w : ι → ℝ) (a : Smooth 𝕜 ι n p)
    (q : Config ι n) :
    arr ((smoothPull g a).ext w q) =
      pullArr (fun x => (g x).1) (arr (a.ext w (act g q))) := by
  have h : ((smoothPull g a).d w).val = (smoothPull g (a.d w)).val := by
    funext q I
    unfold Smooth.val Smooth.coeff
    rw [smoothPull_d]
  rw [← Smooth.val_d, ← Smooth.val_d, h, smoothPull_val]

private theorem pullForm_field (g : ι → Rotation n) (V : FormSp 𝕜 (area ι n) p)
    (W : Config ι n → Arr 𝕜 ι n p)
    (hW : (V : Config ι n → Arr 𝕜 ι n p) =ᵐ[area ι n] W) :
    (pullForm g p V : Config ι n → Arr 𝕜 ι n p) =ᵐ[area ι n]
      fun q => pullArr (fun x => (g x).1) (W (act g q)) := by
  filter_upwards [pullForm_ae g V,
    hW.comp_tendsto (act_preserving g).quasiMeasurePreserving.tendsto_ae] with q h₁ h₂
  rw [h₁, arrayMap_apply]
  exact congrArg (pullArr (fun x => (g x).1)) h₂

private abbrev FormPair (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Fintype ι] (n p : ℕ) :=
  WithLp 2 (FormSp 𝕜 (area ι n) p × FormSp 𝕜 (area ι n) (p + 1))

private theorem pullForm_graph (g : ι → Rotation n) (w : ι → ℝ) (P : FormPair 𝕜 ι n p)
    (hP : P ∈ extGraph 𝕜 (area ι n) w p) :
    WithLp.toLp 2 (pullForm g p P.fst, pullForm g (p + 1) P.snd) ∈
      extGraph 𝕜 (area ι n) w p := by
  let E := FormSp 𝕜 (area ι n) p
  let F := FormSp 𝕜 (area ι n) (p + 1)
  let J := (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap
  let A := J.comp
    (((pullForm g p).toContinuousLinearMap.comp (WithLp.fstL 2 𝕜 E F)).prod
      ((pullForm g (p + 1)).toContinuousLinearMap.comp (WithLp.sndL 2 𝕜 E F)))
  let G := extGraph 𝕜 (area ι n) w p
  let K := G.comap A.toLinearMap
  have hK : IsClosed (K : Set (FormPair 𝕜 ι n p)) :=
    (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  suffices G ≤ K from this hP
  apply Submodule.topologicalClosure_minimal _ _ hK
  apply Submodule.span_le.mpr
  rintro Q ⟨a, h₁, h₂⟩
  change A Q ∈ G
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨smoothPull g a, ?_, ?_⟩
  · exact (pullForm_field g Q.fst _ h₁).trans
      (Filter.EventuallyEq.of_eq (funext (smoothPull_val g a))).symm
  · exact (pullForm_field g Q.snd _ h₂).trans
      (Filter.EventuallyEq.of_eq (funext (smoothPull_ext g w a))).symm

private theorem adjoint_transport {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F] (G : Submodule 𝕜 (WithLp 2 (E × F)))
    (L : E →ₗᵢ[𝕜] E) (M : F →ₗᵢ[𝕜] F) (L' : E → E) (M' : F → F)
    (hL : Function.RightInverse L' L) (hM : Function.RightInverse M' M)
    (hG : ∀ P ∈ G, WithLp.toLp 2 (L' P.fst, M' P.snd) ∈ G)
    {V : E} {T : F} (h : GraphAdjoint G T V) : GraphAdjoint G (M T) (L V) := by
  intro P hP
  have hp := h _ (hG P hP)
  change ⟪V, L' P.fst⟫_𝕜 = ⟪T, M' P.snd⟫_𝕜 at hp
  rw [← hL P.fst, ← hM P.snd, L.inner_map_map, M.inner_map_map]
  exact hp

private theorem pullForm_rightInverse (g : ι → Rotation n) (p : ℕ) :
    Function.RightInverse (pullForm (𝕜 := 𝕜) (fun x => (g x)⁻¹) p) (pullForm g p) := by
  intro V
  simpa only [inv_inv] using pullForm_inv (fun x => (g x)⁻¹) V

private theorem pullForm_adjoint (g : ι → Rotation n) (w : ι → ℝ)
    (V : FormSp 𝕜 (area ι n) p) (T : FormSp 𝕜 (area ι n) (p + 1))
    (h : GraphAdjoint (extGraph 𝕜 (area ι n) w p) T V) :
    GraphAdjoint (extGraph 𝕜 (area ι n) w p) (pullForm g (p + 1) T) (pullForm g p V) := by
  let E := FormSp 𝕜 (area ι n) p
  let F := FormSp 𝕜 (area ι n) (p + 1)
  let G := extGraph 𝕜 (area ι n) w p
  let g' := fun x => (g x)⁻¹
  let L : E →ₗᵢ[𝕜] E := pullForm g p
  let M : F →ₗᵢ[𝕜] F := pullForm g (p + 1)
  let L' : E → E := pullForm g' p
  let M' : F → F := pullForm g' (p + 1)
  have hL : Function.RightInverse L' L := pullForm_rightInverse (𝕜 := 𝕜) g p
  have hM : Function.RightInverse M' M := pullForm_rightInverse (𝕜 := 𝕜) g (p + 1)
  have hG : ∀ P ∈ G, WithLp.toLp 2 (L' P.fst, M' P.snd) ∈ G :=
    pullForm_graph (𝕜 := 𝕜) g' w
  exact adjoint_transport (𝕜 := 𝕜) (E := E) (F := F) G L M L' M' hL hM hG (V := V) (T := T) h

end
end FormPullback

theorem FormPullback.proof : FormPullback.Stmt := by
  intro 𝕜 _ ι _ n g a ha
  have he : a = FormPullback.act g := by
    funext q x
    exact Subtype.ext ((ha q x).trans (HaarAverage.rotate_val _ _).symm)
  subst a
  refine ⟨FormPullback.pullEquiv g, fun p V => ?_, fun p w V T => ⟨?_, ?_⟩⟩
  · exact FormPullback.pullForm_field g V _ Filter.EventuallyEq.rfl
  · exact FormPullback.pullForm_graph g w (WithLp.toLp 2 (V, T))
  · exact FormPullback.pullForm_adjoint g w V T

end SigmaModel.Bg

