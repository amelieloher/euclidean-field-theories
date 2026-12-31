module

public import SigmaModel.Statements.FormCalc.Score
import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow

/-!
# RotationDivergence
The weighted codifferential of a rotation with site amplitudes and speeds
(L5417, L5731–L5735, L5752, L5762).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc

open Bg
open Bg.FormClasses (sum_smul_basisVec inner_basisVec)

noncomputable section

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n : ℕ}

private def generator (A : Matrix (Fin n) (Fin n) ℝ) : Amb n →L[ℝ] Amb n :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

private theorem generator_skew {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) :
    SpinSkew (generator A) := by
  have hadj : (Matrix.toEuclideanLin A).adjoint = -(Matrix.toEuclideanLin A) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA, map_neg]
  intro u v
  change ⟪Matrix.toEuclideanLin A u, v⟫_ℝ = -⟪u, Matrix.toEuclideanLin A v⟫_ℝ
  rw [← LinearMap.adjoint_inner_right, hadj, LinearMap.neg_apply, inner_neg_right]

private theorem skew_inner_self (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B) (v : Amb n) :
    ⟪B v, v⟫_ℝ = 0 := by
  have h := hB v v
  linarith only [h, real_inner_comm v (B v)]

private theorem isometry_det_sq (r : Amb n ≃ₗᵢ[ℝ] Amb n) :
    LinearMap.det (r.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) ^ 2 = 1 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have h := e.det_to_matrix_orthonormalBasis_real (e.map r)
  let L : Amb n →ₗ[ℝ] Amb n := r.toLinearEquiv
  change e.toBasis.det (L ∘ e) = 1 ∨ e.toBasis.det (L ∘ e) = -1 at h
  have he : e.toBasis.det (⇑e) = 1 := e.toBasis.det_self
  rw [e.toBasis.det_comp, he, mul_one] at h
  exact sq_eq_one_iff.mpr h

private theorem rotation_det (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B) (t : ℝ) :
    LinearMap.det ((rotationExpIso B hB t).toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 := by
  let r := rotationExpIso B hB (t / 2)
  have h : ((rotationExpIso B hB t).toLinearEquiv : Amb n →ₗ[ℝ] Amb n) =
      (r.toLinearEquiv : Amb n →ₗ[ℝ] Amb n).comp (r.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) := by
    ext1 v
    have ht : t = t / 2 + t / 2 := by ring
    change NormedSpace.exp (t • B) v =
      (NormedSpace.exp ((t / 2) • B) * NormedSpace.exp ((t / 2) • B)) v
    rw [← rotationExp_add, ← ht]
  rw [h, LinearMap.det_comp, ← pow_two, isometry_det_sq]

private theorem affine_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  change HasDerivAt ((fun _ : ℝ => u) + fun t => t • v) v 0
  simpa only [one_smul, zero_add, id_eq] using
    (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const v)

private def atSite (x : ι) : Amb n →L[ℝ] (ι → Amb n) := by
  classical
  exact ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x
private theorem weight_deriv_off (K : (ι → Amb n) → ℝ) (hK : Differentiable ℝ K)
    (P : Set ι) (hlocal : ∀ u v, Set.EqOn u v P → K u = K v)
    (u : ι → Amb n) (x : ι) (hx : x ∉ P) (v : Amb n) :
    fderiv ℝ K u (atSite x v) = 0 := by
  classical
  let path := fun t : ℝ => u + t • atSite x v
  have hz : path 0 = u := by simp [path]
  have hF : HasFDerivAt K (fderiv ℝ K u) (path 0) := hz.symm ▸ (hK u).hasFDerivAt
  have h := hF.comp_hasDerivAt 0 (affine_deriv u (atSite x v))
  have he : K ∘ path = fun _ => K u := by
    funext t
    apply hlocal
    intro y hy
    have hyx : y ≠ x := fun e => hx (e ▸ hy)
    simp [path, atSite, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hyx]
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

omit [RCLike 𝕜] in
private theorem weight_deriv_all (K : (ι → Amb n) → ℝ) (hK : Differentiable ℝ K)
    (hrot : ∀ r : Amb n ≃ₗᵢ[ℝ] Amb n,
      LinearMap.det (r.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 →
      ∀ u, K (fun x => r (u x)) = K u)
    (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B) (u : ι → Amb n) :
    fderiv ℝ K u (fun x => B (u x)) = 0 := by
  let path := fun (t : ℝ) (x : ι) => rotationExpIso B hB t (u x)
  have hz : path 0 = u := by
    funext x
    simp [path, rotationExpIso_apply, rotationExp_zero]
  have hd : HasDerivAt path (fun x => B (u x)) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    simpa [path, rotationExpIso_apply, rotationExp_zero] using
      (hasDerivAt_rotationExp_apply B 0 (u x))
  have hF : HasFDerivAt K (fderiv ℝ K u) (path 0) := hz.symm ▸ (hK u).hasFDerivAt
  have h := hF.comp_hasDerivAt 0 hd
  have he : K ∘ path = fun _ => K u := by
    funext t
    exact hrot _ (rotation_det B hB t) u
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

private theorem sum_atSite (v : ι → Amb n) :
    ∑ x, atSite x (v x) = v := by
  classical
  funext y
  simp only [Finset.sum_apply, atSite, ContinuousLinearMap.single_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hxy
    exact Pi.single_eq_of_ne hxy.symm _
  · simp

private theorem weight_sum (K : (ι → Amb n) → ℝ) (hK : Differentiable ℝ K)
    (P : Set ι) (hlocal : ∀ u v, Set.EqOn u v P → K u = K v)
    (hrot : ∀ r : Amb n ≃ₗᵢ[ℝ] Amb n,
      LinearMap.det (r.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 →
      ∀ u, K (fun x => r (u x)) = K u)
    (f : ι → 𝕜) (hf : ∀ x ∈ P, ∀ y ∈ P, f x = f y)
    (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B) (u : ι → Amb n) :
    ∑ x, f x * (fderiv ℝ K u (atSite x (B (u x))) : 𝕜) = 0 := by
  classical
  let d : ι → ℝ := fun x => fderiv ℝ K u (atSite x (B (u x)))
  have hoff (x : ι) (hx : x ∉ P) : d x = 0 :=
    weight_deriv_off K hK P hlocal u x hx _
  have hsum : ∑ x, d x = 0 := by
    change ∑ x, fderiv ℝ K u (atSite x (B (u x))) = 0
    rw [← map_sum, sum_atSite]
    exact weight_deriv_all K hK hrot B hB u
  change ∑ x, f x * (d x : 𝕜) = 0
  by_cases hp : P.Nonempty
  · obtain ⟨a, ha⟩ := hp
    calc
      _ = ∑ x, f a * (d x : 𝕜) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ P
        · rw [hf x hx a ha]
        · simp [hoff x hx]
      _ = 0 := by
        rw [← Finset.mul_sum, ← RCLike.ofReal_sum, hsum]
        simp
  · exact Finset.sum_eq_zero fun x _ => by simp [hoff x (fun hx => hp ⟨x, hx⟩)]

private theorem pair_smooth (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (pairPotential β c g) := by
  have hp (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ι → Amb n => u x) :=
    contDiff_apply ℝ (Amb n) x
  have hb (x y : ι) :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ι → Amb n => c x y * ⟪u x, u y⟫_ℝ) :=
    contDiff_const.mul ((hp x).inner ℝ (hp y))
  have hg (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ι → Amb n => ⟪g x, u x⟫_ℝ) :=
    contDiff_const.inner ℝ (hp x)
  unfold pairPotential
  fun_prop

private theorem pair_deriv (β : ℝ) (c : ι → ι → ℝ) (hc : ∀ x y, c x y = c y x)
    (g : ι → Amb n) (u v : ι → Amb n) :
    fderiv ℝ (pairPotential β c g) u v =
      -(β * ((∑ x, ∑ y, c x y * ⟪v x, u y⟫_ℝ) + ∑ x, ⟪g x, v x⟫_ℝ)) := by
  have hb (x y : ι) :=
    ((affine_deriv (u x) (v x)).inner ℝ (affine_deriv (u y) (v y))).const_mul (c x y)
  have hb' := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun y _ => hb x y
  have hg := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    (hasDerivAt_const (0 : ℝ) (g x)).inner ℝ (affine_deriv (u x) (v x))
  have hpath :
      HasDerivAt (fun t : ℝ => pairPotential β c g (u + t • v))
        (-(β * ((∑ x, ∑ y, c x y * (⟪u x, v y⟫_ℝ + ⟪v x, u y⟫_ℝ)) / 2 +
          ∑ x, ⟪g x, v x⟫_ℝ))) 0 := by
    convert (((hb'.div_const 2).add hg).const_mul β).neg using 1 <;>
      first
      | (funext t; simp only [pairPotential, Pi.neg_apply, Pi.add_apply, Pi.smul_apply])
      | simp only [zero_smul, add_zero, inner_zero_left]
  have hF : HasFDerivAt (pairPotential β c g) (fderiv ℝ (pairPotential β c g) u)
      (u + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((pair_smooth β c g).differentiable (by simp) u).hasFDerivAt
  have hcomp := hF.comp_hasDerivAt 0 (affine_deriv u v)
  change HasDerivAt (fun t : ℝ => pairPotential β c g (u + t • v)) _ 0 at hcomp
  have he := hcomp.unique hpath
  have hs : (∑ x, ∑ y, c x y * ⟪u x, v y⟫_ℝ) = ∑ x, ∑ y, c x y * ⟪v x, u y⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [hc y x, real_inner_comm]
  rw [he]
  simp only [mul_add, Finset.sum_add_distrib, hs]
  ring

private theorem pair_deriv_site (β : ℝ) (c : ι → ι → ℝ) (hc : ∀ x y, c x y = c y x)
    (g : ι → Amb n) (u : ι → Amb n) (x : ι) (v : Amb n) :
    fderiv ℝ (pairPotential β c g) u (atSite x v) =
      -(β * ((∑ y, c x y * ⟪v, u y⟫_ℝ) + ⟪v, g x⟫_ℝ)) := by
  classical
  have hb : (∑ z, ∑ y, c z y * ⟪atSite x v z, u y⟫_ℝ) = ∑ y, c x y * ⟪v, u y⟫_ℝ := by
    rw [Finset.sum_eq_single x]
    · simp [atSite, ContinuousLinearMap.single_apply]
    · intro z _ hz
      simp [atSite, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hz]
    · simp
  have hg : (∑ z, ⟪g z, atSite x v z⟫_ℝ) = ⟪v, g x⟫_ℝ := by
    rw [Finset.sum_eq_single x]
    · simp [atSite, ContinuousLinearMap.single_apply, real_inner_comm (g x) v]
    · intro z _ hz
      simp [atSite, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hz]
    · simp
  rw [pair_deriv β c hc, hb, hg]

private theorem pair_sum (β : ℝ) (c : ι → ι → ℝ) (hc : ∀ x y, c x y = c y x)
    (g : ι → Amb n) (f : ι → 𝕜) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (u : ι → Amb n) :
    ∑ x, f x * (fderiv ℝ (pairPotential β c g) u (atSite x (generator A (u x))) : 𝕜) =
      rotScore β c g f A u := by
  let C : ι → ι → 𝕜 := fun x y => (c x y : 𝕜) * (⟪generator A (u x), u y⟫_ℝ : 𝕜)
  have hC (x y : ι) : C y x = -C x y := by
    change (c y x : 𝕜) * (⟪generator A (u y), u x⟫_ℝ : 𝕜) = _
    rw [hc y x, generator_skew hA (u y) (u x), real_inner_comm (generator A (u x)) (u y),
      RCLike.ofReal_neg, mul_neg]
  have hflip : (∑ x, ∑ y, f y * C x y) = -(∑ x, ∑ y, f x * C x y) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [hC x y, mul_neg]
  have hbond : (∑ x, ∑ y, (f x - f y) * C x y) / 2 = ∑ x, ∑ y, f x * C x y := by
    simp only [sub_mul, Finset.sum_sub_distrib, hflip]
    ring
  let G : ι → 𝕜 := fun x => (⟪generator A (u x), g x⟫_ℝ : 𝕜)
  have hScore :
      rotScore β c g f A u =
        -((β : 𝕜) * ((∑ x, ∑ y, (f x - f y) * C x y) / 2 + ∑ x, f x * G x)) := by
    unfold rotScore
    congr 4
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      change _ = (f x - f y) * ((c x y : 𝕜) *
        (⟪Matrix.toEuclideanLin A (u x), u y⟫_ℝ : 𝕜))
      ring
  rw [hScore, hbond]
  simp only [pair_deriv_site β c hc, RCLike.ofReal_neg, RCLike.ofReal_mul,
    RCLike.ofReal_add, RCLike.ofReal_sum]
  change ∑ x, f x * (-((β : 𝕜) * ((∑ y, C x y) + G x))) = _
  simp_rw [mul_neg, mul_left_comm (f _) (β : 𝕜), ← neg_mul, ← Finset.mul_sum,
    mul_add, Finset.sum_add_distrib]
  ring

private def localFormMap (B : Amb n →L[ℝ] Amb n) (x : ι) :
    (ι → Amb n) →L[ℝ] ((ι → Amb n) →L[ℝ] 𝕜) :=
  let p : (ι → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj x
  let castForm := ContinuousLinearMap.compL ℝ (Amb n) ℝ 𝕜 RCLike.ofRealCLM
  let pullback := (ContinuousLinearMap.compL ℝ (ι → Amb n) (Amb n) 𝕜).flip p
  pullback.comp (castForm.comp ((innerSL ℝ).comp (B.comp p)))

private def rotForm (a : ι → 𝕜) (B : Amb n →L[ℝ] Amb n) : Smooth 𝕜 ι n 1 :=
  let L : (ι → Amb n) →L[ℝ] ((ι → Amb n) →L[ℝ] 𝕜) := ∑ x, a x • localFormMap B x
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv
  ⟨fun u => e (L u), e.toContinuousLinearMap.contDiff.comp L.contDiff⟩

private theorem rotForm_eval (a : ι → 𝕜) (B : Amb n →L[ℝ] Amb n) (u : ι → Amb n)
    (v : Fin 1 → ι → Amb n) :
    (rotForm a B).toFun u v = ∑ x, a x * (⟪B (u x), v 0 x⟫_ℝ : 𝕜) := by
  change (∑ x, a x • localFormMap B x) u (v 0) = _
  simp only [_root_.sum_apply]
  rfl

private theorem rotForm_coeff (a : ι → 𝕜) (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B)
    (I : Idx ι n 1) (u : ι → Amb n) :
    (rotForm a B).coeff I u = a (I 0).1 * ((B (u (I 0).1) (I 0).2 : ℝ) : 𝕜) := by
  classical
  rw [Smooth.coeff, rotForm_eval, Finset.sum_eq_single (I 0).1]
  · simp only [ambFrame, Pi.single_eq_same, tang, inner_sub_right, real_inner_smul_right,
      skew_inner_self B hB, mul_zero, sub_zero, inner_basisVec]
  · intro y _ hy
    simp [ambFrame, Pi.single_eq_of_ne hy]
  · simp

private theorem coeff_fderiv (a : ι → 𝕜) (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B)
    (I : Idx ι n 1) (u v : ι → Amb n) :
    fderiv ℝ ((rotForm a B).coeff I) u v =
      a (I 0).1 * ((B (v (I 0).1) (I 0).2 : ℝ) : 𝕜) := by
  let L : (ι → Amb n) →L[ℝ] 𝕜 :=
    a (I 0).1 • RCLike.ofRealCLM.comp ((innerSL ℝ (basisVec (I 0).2)).comp
      (B.comp (ContinuousLinearMap.proj (I 0).1)))
  have hL (z : ι → Amb n) : L z = a (I 0).1 * ((B (z (I 0).1) (I 0).2 : ℝ) : 𝕜) := by
    change _ * (⟪basisVec (I 0).2, B (z (I 0).1)⟫_ℝ : 𝕜) = _
    rw [real_inner_comm, inner_basisVec]
  have he : (rotForm a B).coeff I = L :=
    funext fun z => (rotForm_coeff a B hB I z).trans (hL z).symm
  rw [he, L.fderiv, hL]

private theorem trace_zero (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B) (v : Amb n) :
    ∑ i : Fin n, (B (tang v (basisVec i))) i = 0 := by
  calc
    _ = -(∑ i : Fin n, v i * ⟪B v, basisVec i⟫_ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← inner_basisVec, tang, map_sub, map_smul, inner_sub_left, real_inner_smul_left,
        skew_inner_self B hB, zero_sub, inner_basisVec]
    _ = -⟪B v, v⟫_ℝ := by
      simp_rw [← real_inner_smul_right, ← inner_sum, sum_smul_basisVec]
    _ = 0 := by rw [skew_inner_self B hB, neg_zero]

omit [Fintype ι] in
private theorem rotation_frame_sum (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B)
    (q : Config ι n) (x : ι) :
    ∑ i : Fin n, (B (ambient q x)) i • frame q (x, i) = atSite x (B (ambient q x)) := by
  classical
  let v := ambient q x
  let P : Amb n →L[ℝ] Amb n :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ v).smulRight v
  have h (i : Fin n) : frame q (x, i) = (atSite x ∘L P) (basisVec i) := rfl
  simp_rw [h, ← map_smul, ← map_sum, sum_smul_basisVec]
  change atSite x (tang v (B v)) = atSite x (B v)
  rw [tang, real_inner_comm (B v) v, skew_inner_self B hB, zero_smul, sub_zero]

omit [Fintype ι] in
private theorem drift_sum (U : (ι → Amb n) → ℝ)
    (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B) (q : Config ι n) (x : ι) :
    ∑ i : Fin n, (fderiv ℝ U (ambient q) (frame q (x, i)) : 𝕜) *
        ((B (ambient q x)) i : 𝕜) =
      (fderiv ℝ U (ambient q) (atSite x (B (ambient q x))) : 𝕜) := by
  simp only [← RCLike.ofReal_mul, ← RCLike.ofReal_sum]
  congr 1
  simp_rw [mul_comm (fderiv ℝ U (ambient q) _) _, ← smul_eq_mul, ← map_smul,
    ← map_sum, rotation_frame_sum B hB]

omit [Fintype ι] in
private theorem frame_at_site (q : Config ι n) (x : ι) (i : Fin n) :
    frame q (x, i) x = tang (ambient q x) (basisVec i) := by
  classical
  simp [frame, ambFrame]

private theorem codiff_eq_sum (U : (ι → Amb n) → ℝ) (w : ι → ℝ) (hw : ∀ x, w x ≠ 0)
    (f : ι → 𝕜) (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B)
    (q : Config ι n) (I : Idx ι n 0) :
    (rotForm (fun x => f x / (w x : 𝕜)) B).codiff U w q I =
      ∑ x, f x * (fderiv ℝ U (ambient q) (atSite x (B (ambient q x))) : 𝕜) := by
  simp only [Smooth.codiff, Fintype.sum_prod_type, Smooth.val, rotForm_coeff _ B hB,
    coeff_fderiv _ B hB, Fin.cons_zero, frame_at_site]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hn : (w x : 𝕜) ≠ 0 :=
    fun h => hw x (RCLike.ofReal_injective (h.trans RCLike.ofReal_zero.symm))
  have hwf : (w x : 𝕜) * (f x / (w x : 𝕜)) = f x := by field_simp
  calc
    _ = ∑ i : Fin n, f x * ((fderiv ℝ U (ambient q) (frame q (x, i)) : 𝕜) *
        ((B (ambient q x)) i : 𝕜) - ((B (tang (ambient q x) (basisVec i))) i : 𝕜)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = ((w x : 𝕜) * (f x / (w x : 𝕜))) *
            ((fderiv ℝ U (ambient q) (frame q (x, i)) : 𝕜) * ((B (ambient q x)) i : 𝕜) -
              ((B (tang (ambient q x) (basisVec i))) i : 𝕜)) := by ring
        _ = _ := by rw [hwf]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, drift_sum U B hB,
        ← RCLike.ofReal_sum, trace_zero B hB, RCLike.ofReal_zero, sub_zero]

theorem RotationDivergence.proof : RotationDivergence.Stmt := by
  intro 𝕜 _ ι _ n β c g K P f w A hc hK hlocal hrot hf hw hA
  let U := fun u => pairPotential β c g u + K u
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := (pair_smooth β c g).add hK
  let a := rotForm (fun x => f x / (w x : 𝕜)) (generator A)
  have ha : a.val = rotArr (fun x => f x / (w x : 𝕜)) (fun _ => A) := by
    funext q I
    exact rotForm_coeff _ _ (generator_skew hA) I (ambient q)
  have hd : a.codiff U w = fun q => funArr (rotScore β c g f A (ambient q)) := by
    funext q I
    rw [codiff_eq_sum U w hw f (generator A) (generator_skew hA)]
    have hs := (pair_smooth β c g).differentiable (by simp)
    have ht := hK.differentiable (by simp)
    change (∑ x, f x * (fderiv ℝ (pairPotential β c g + K) (ambient q)
      (atSite x (generator A (ambient q x))) : 𝕜)) = _
    rw [fderiv_add (hs _) (ht _)]
    simp only [add_apply, RCLike.ofReal_add, mul_add, Finset.sum_add_distrib]
    rw [weight_sum K ht P hlocal hrot f hf (generator A) (generator_skew hA), add_zero,
      pair_sum β c hc g f A hA]
    rfl
  let := Bg.Codifferential.finite_expLaw hU.continuous
  obtain ⟨⟨b, hb⟩, hadj⟩ := SmoothFormCodiff.proof 𝕜 ι n 0 U hU w a
  have h1 := ((SmoothFormClass.proof 𝕜 ι n 1 a w).2.2 (expLaw U)).1
  have h2 := ((SmoothFormClass.proof 𝕜 ι n 0 b w).2.2 (expLaw U)).1
  let V := rotArr (fun x => f x / (w x : 𝕜)) (fun _ => A)
  let S : Config ι n → Idx ι n 0 → 𝕜 := fun q => funArr (rotScore β c g f A (ambient q))
  change IsClass (cls (expLaw U) V) V ∧ IsClass (cls (expLaw U) S) S ∧
    GraphAdjoint (extGraph 𝕜 (expLaw U) w 0) (cls (expLaw U) V) (cls (expLaw U) S)
  rw [← show a.val = V from ha, ← show a.codiff U w = S from hd]
  exact ⟨h1, hb ▸ h2, hadj⟩

end

end SigmaModel.FormCalc
