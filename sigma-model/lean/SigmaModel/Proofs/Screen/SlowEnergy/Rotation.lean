module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import SigmaModel.Statements.FormCalc.Score
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import SigmaModel.Proofs.Bg.Forms.Mixed.SiteProjection

/-!
# Rotation sources for ScreenSlowEnergy and ScreenSmallEnergy

The screened rotation, its diagonal exterior derivative, and the score
in L5731–L5755 and L5829–L5844.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenEnergy

open FormCalc Bg Bg.Codifferential

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

abbrev RotationMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The real linear map on the spin space associated to a rotation matrix. -/
abbrev rotationMap (A : RotationMatrix n) : Amb n →L[ℝ] Amb n :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A

theorem planeGen_skew (i j : Fin n) : (planeGen i j).transpose = -planeGen i j := by
  simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

theorem rotationMap_skew {A : RotationMatrix n} (hA : A.transpose = -A) :
    SpinSkew (rotationMap A) := by
  have hs : star A = -A := by
    change A.conjTranspose = -A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have h := map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) A
  rw [hs, map_neg, ContinuousLinearMap.star_eq_adjoint] at h
  intro u v
  rw [← ContinuousLinearMap.adjoint_inner_right, ← h]
  simp

theorem rotationMap_self {A : RotationMatrix n} (hA : A.transpose = -A) (u : Amb n) :
    ⟪u, rotationMap A u⟫_ℝ = 0 := by
  linarith [rotationMap_skew hA u u, real_inner_comm u (rotationMap A u)]

def rotationField (f : ι → ℝ) (A : RotationMatrix n) :
    (ι → Amb n) →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.pi fun x => f x • (rotationMap A).comp (ContinuousLinearMap.proj x)

omit [Fintype ι] in
private theorem rotationField_apply (f : ι → ℝ) (A : RotationMatrix n)
    (u : ι → Amb n) (x : ι) :
    rotationField f A u x = f x • rotationMap A (u x) := rfl

private def rotationFormMap (f : ι → ℝ) (A : RotationMatrix n) :
    (ι → Amb n) →L[ℝ] ((ι → Amb n) [⋀^Fin 1]→L[ℝ] ℝ) :=
  let L : (ι → Amb n) →L[ℝ] ((ι → Amb n) →L[ℝ] ℝ) :=
    ∑ x, (((ContinuousLinearMap.compL ℝ (ι → Amb n) (Amb n) ℝ).flip
      (ContinuousLinearMap.proj x)).comp (innerSL ℝ)).comp
      ((ContinuousLinearMap.proj x).comp (rotationField f A))
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv
  e.toContinuousLinearMap.comp L

private theorem rotationFormMap_apply (f : ι → ℝ) (A : RotationMatrix n)
    (u : ι → Amb n) (v : Fin 1 → ι → Amb n) :
    rotationFormMap f A u v = ∑ x, ⟪rotationField f A u x, v 0 x⟫_ℝ := by
  change (∑ x, (((ContinuousLinearMap.compL ℝ (ι → Amb n) (Amb n) ℝ).flip
    (ContinuousLinearMap.proj x)).comp (innerSL ℝ)).comp
    ((ContinuousLinearMap.proj x).comp (rotationField f A))) u (v 0) = _
  simp only [_root_.sum_apply]
  rfl

/-- Smooth one-form with site amplitudes multiplying the same skew generator. -/
def rotationForm (f : ι → ℝ) (A : RotationMatrix n) : Smooth ℝ ι n 1 :=
  ⟨rotationFormMap f A, (rotationFormMap f A).contDiff⟩

private theorem rotationForm_frame (f : ι → ℝ) (A : RotationMatrix n)
    (u : ι → Amb n) (q : Config ι n) (I : Idx ι n 1) :
    rotationFormMap f A u (fun k => frame q (I k)) =
      f (I 0).1 * ⟪rotationMap A (u (I 0).1), tang (q (I 0).1) (basisVec (I 0).2)⟫_ℝ := by
  classical
  rw [rotationFormMap_apply, Finset.sum_eq_single (I 0).1]
  · rw [rotationField_apply]
    simp [frame, ambFrame, ambient, real_inner_smul_left]
  · intro y _ hy
    simp [frame, ambFrame, Pi.single_eq_of_ne hy]
  · simp

theorem rotationForm_val (f : ι → ℝ) (A : RotationMatrix n) (hA : A.transpose = -A) :
    (rotationForm f A).val = rotArr f (fun _ => A) := by
  classical
  funext q I
  change rotationFormMap f A (ambient q) (fun k => frame q (I k)) = _
  rw [rotationForm_frame]
  simp only [rotArr, oneArr, ambient, tang, inner_sub_right, real_inner_smul_right,
    show ⟪rotationMap A (q (I 0).1), (q (I 0).1 : Amb n)⟫_ℝ = 0 by
      rw [real_inner_comm]; exact rotationMap_self hA _, mul_zero, sub_zero,
    FormClasses.inner_basisVec, RCLike.ofReal_real_eq_id, id_eq]
  rfl

open Classical in
private theorem rotationForm_ext_term (f : ι → ℝ) (A : RotationMatrix n)
    (q : Config ι n) (J : Idx ι n 2) (k : Fin 2) :
    (fderiv ℝ (rotationForm f A).toFun (ambient q) (frame q (J k)))
      (fun l => frame q (J (k.succAbove l))) =
      if (J k).1 = (J (k.succAbove 0)).1 then
        f (J k).1 * ⟪rotationMap A (tang (q (J k).1) (basisVec (J k).2)),
          tang (q (J (k.succAbove 0)).1) (basisVec (J (k.succAbove 0)).2)⟫_ℝ
      else 0 := by
  classical
  change (fderiv ℝ (rotationFormMap f A) (ambient q) (frame q (J k))) _ = _
  rw [ContinuousLinearMap.fderiv]
  change rotationFormMap f A (frame q (J k)) (fun l => frame q ((J ∘ k.succAbove) l)) = _
  rw [rotationForm_frame]
  by_cases h : (J k).1 = (J (k.succAbove 0)).1
  · simp only [Function.comp_apply, frame, ambFrame, ambient, h, Pi.single_eq_same, ite_true]
  · simp only [Function.comp_apply, frame, ambFrame, ambient, Pi.single_eq_of_ne (Ne.symm h),
      map_zero, inner_zero_left, mul_zero, ite_eq_right h]

/-- The exterior derivative of a site rotation has equal labels in its two slots. -/
theorem rotationForm_ext_offdiag (f w : ι → ℝ) (A : RotationMatrix n)
    (q : Config ι n) (J : Idx ι n 2) (hJ : (J 0).1 ≠ (J 1).1) :
    (rotationForm f A).ext w q J = 0 := by
  classical
  rw [Smooth.ext, Fin.sum_univ_two]
  simp only [rotationForm_ext_term, show (0 : Fin 2).succAbove 0 = 1 from rfl,
    show (1 : Fin 2).succAbove 0 = 0 from rfl, ite_eq_right hJ, ite_eq_right hJ.symm,
    mul_zero, add_zero]

/-- Multiplying the amplitude at its site commutes with the exterior derivative
of a rotation. Each nonzero derivative coefficient has equal labels. -/
theorem rotationForm_ext_mul (a f w : ι → ℝ) (A : RotationMatrix n)
    (q : Config ι n) (J : Idx ι n 2) :
    (rotationForm (fun x => a x * f x) A).ext w q J =
      a ((J 0).1) * (rotationForm f A).ext w q J := by
  classical
  by_cases hJ : (J 0).1 = (J 1).1
  · rw [Smooth.ext, Smooth.ext, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotationForm_ext_term,
      show (0 : Fin 2).succAbove 0 = 1 from rfl, show (1 : Fin 2).succAbove 0 = 0 from rfl,
      hJ, ite_true, RCLike.ofReal_real_eq_id, id_eq]
    ring
  · rw [rotationForm_ext_offdiag _ _ _ _ _ hJ, rotationForm_ext_offdiag _ _ _ _ _ hJ, mul_zero]

/-- Smooth degree-zero form representing an ambient scalar score. -/
def scoreForm (S : SmoothFun ι n) : Smooth ℝ ι n 0 :=
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℝ (Fin 0)
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  ⟨L ∘ S.toFun, L.contDiff.comp S.smooth⟩

theorem scoreForm_val (S : SmoothFun ι n) :
    (scoreForm S).val = fun q => funArr (S.toFun (ambient q)) := by
  funext q I
  rfl

theorem scoreForm_ext (S : SmoothFun ι n) (w : ι → ℝ) (q : Config ι n)
    (I : Idx ι n 1) :
    (scoreForm S).ext w q I = w (I 0).1 * fderiv ℝ S.toFun (ambient q) (frame q (I 0)) := by
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℝ (Fin 0)
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : fderiv ℝ (scoreForm S).toFun (ambient q) = L.comp (fderiv ℝ S.toFun (ambient q)) :=
    (L.hasFDerivAt.comp _ (S.smooth.differentiable (by simp) _).hasFDerivAt).fderiv
  rw [Smooth.ext, Fin.sum_univ_one, hd]
  simp only [Fin.val_zero, pow_zero, one_mul, ContinuousLinearMap.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq]
  rfl

private theorem rotationForm_coeff (f : ι → ℝ) (A : RotationMatrix n)
    (hA : A.transpose = -A) (I : Idx ι n 1) :
    (rotationForm f A).coeff I = fun u => f (I 0).1 * rotationMap A (u (I 0).1) (I 0).2 := by
  classical
  funext u
  change rotationFormMap f A u (fun k => ambFrame u (I k)) = _
  rw [rotationFormMap_apply, Finset.sum_eq_single (I 0).1]
  · rw [rotationField_apply]
    simp only [ambFrame, Pi.single_eq_same, real_inner_smul_left, tang, inner_sub_right,
      real_inner_smul_right, FormClasses.inner_basisVec]
    rw [real_inner_comm (u (I 0).1), rotationMap_self hA, mul_zero, mul_zero, sub_zero]
  · intro y _ hy
    simp [ambFrame, Pi.single_eq_of_ne hy]
  · simp

private theorem rotation_trace (A : RotationMatrix n) (hA : A.transpose = -A) (v : Amb n) :
    ∑ i, rotationMap A (tang v (basisVec i)) i = 0 := by
  have hd (i : Fin n) : rotationMap A (basisVec i) i = 0 := by
    have h := rotationMap_self hA (basisVec i)
    rwa [real_inner_comm, FormClasses.inner_basisVec] at h
  simp only [tang, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, hd, zero_sub,
    Finset.sum_neg_distrib, FormClasses.inner_basisVec, smul_eq_mul]
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, neg_eq_zero]
    using rotationMap_self hA v

private theorem rotationForm_codiff_site (U : (ι → Amb n) → ℝ) (w f : ι → ℝ)
    (A : RotationMatrix n) (hA : A.transpose = -A) (x : ι) (q : Config ι n) :
    (∑ i : Fin n, w x * (
      fderiv ℝ U (ambient q) (frame q (x, i)) *
        (rotationForm f A).val q (Fin.cons (x, i) (fun j : Fin 0 => Fin.elim0 j)) -
      fderiv ℝ ((rotationForm f A).coeff (Fin.cons (x, i) (fun j : Fin 0 => Fin.elim0 j)))
        (ambient q) (frame q (x, i)))) =
      fderiv ℝ U (ambient q) (w x • f x • atSite x (rotationMap A (q x))) := by
  classical
  let R := rotationMap A (q x)
  have hv (i : Fin n) :
      (rotationForm f A).val q (Fin.cons (x, i) (fun j : Fin 0 => Fin.elim0 j)) = f x * R i := by
    rw [rotationForm_val f A hA]
    rfl
  have hd (i : Fin n) :
      fderiv ℝ ((rotationForm f A).coeff (Fin.cons (x, i) (fun j : Fin 0 => Fin.elim0 j)))
        (ambient q) (frame q (x, i)) = f x * rotationMap A (tang (q x) (basisVec i)) i := by
    rw [rotationForm_coeff f A hA]
    let L : (ι → Amb n) →L[ℝ] ℝ := f x •
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).comp
        ((rotationMap A).comp (ContinuousLinearMap.proj x))
    change fderiv ℝ L (ambient q) (frame q (x, i)) = _
    rw [ContinuousLinearMap.fderiv]
    simp [L, frame, ambFrame, ambient, smul_eq_mul]
  simp_rw [hv, hd, mul_sub, Finset.sum_sub_distrib]
  have ht : ∑ i : Fin n, w x * (f x * rotationMap A (tang (q x) (basisVec i)) i) = 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, rotation_trace A hA, mul_zero, mul_zero]
  rw [ht, sub_zero, map_smul, map_smul]
  simp only [smul_eq_mul, ← Finset.mul_sum]
  congr 1
  calc
    _ = f x * ∑ i : Fin n, fderiv ℝ U (ambient q) (R i • frame q (x, i)) := by
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [← map_sum, frame_sum, tang, rotationMap_self hA, zero_smul, sub_zero]

/-- The ambient score of a screened rotation, also for profiles varying on the pinned labels. -/
def fullScore (U : (ι → Amb n) → ℝ) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (f : ι → ℝ) (A : RotationMatrix n) : SmoothFun ι n :=
  ⟨fun u => fderiv ℝ U u (rotationField f A u),
    (hU.fderiv_right (by simp)).clm_apply (rotationField f A).contDiff⟩

theorem rotationForm_codiff (U : (ι → Amb n) → ℝ) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w f : ι → ℝ) (A : RotationMatrix n) (hA : A.transpose = -A) (hw : ∀ x, w x ≠ 0) :
    (rotationForm (fun x => f x / w x) A).codiff U w = (scoreForm (fullScore U hU f A)).val := by
  classical
  funext q I
  have hI : I = fun j => Fin.elim0 j := funext fun i => Fin.elim0 i
  subst I
  rw [scoreForm_val, Smooth.codiff, Fintype.sum_prod_type]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  simp_rw [rotationForm_codiff_site U w (fun x => f x / w x) A hA]
  simp only [smul_smul, show ∀ x, w x * (f x / w x) = f x by
    intro x; field_simp [hw x], ← map_sum, fullScore, funArr]
  congr 1
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single z]
  · simp [MixedSmooth.siteInclusion_apply, rotationField_apply, ambient]
  · intro x _ hx
    simp [MixedSmooth.siteInclusion_apply, Ne.symm hx]
  · simp

theorem rotationForm_adjoint (U : (ι → Amb n) → ℝ) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (w f : ι → ℝ) (A : RotationMatrix n) (hA : A.transpose = -A) (hw : ∀ x, w x ≠ 0) :
    GraphAdjoint (extGraph ℝ (expLaw U) w 0)
      (cls (expLaw U) (rotationForm (fun x => f x / w x) A).val)
      (cls (expLaw U) (scoreForm (fullScore U hU f A)).val) := by
  rw [← rotationForm_codiff U hU w f A hA hw]
  exact (SmoothFormCodiff.proof ℝ ι n 0 U hU w _).2

/-- Differentiate an ambient function along an affine line. -/
theorem line_deriv (U : (ι → Amb n) → ℝ) (hU : Differentiable ℝ U)
    (u v : ι → Amb n) :
    HasDerivAt (fun t : ℝ => U (u + t • v)) (fderiv ℝ U u v) 0 := by
  have hc : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hz : u + (0 : ℝ) • v = u := by simp
  have hd : HasFDerivAt U (fderiv ℝ U u) (u + (0 : ℝ) • v) := by
    rw [hz]
    exact (hU u).hasFDerivAt
  exact hd.comp_hasDerivAt 0 hc

theorem pairPotential_contDiff (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (pairPotential β c g) := by
  unfold pairPotential
  have hi (i : ι) := contDiff_apply (𝕜 := ℝ) (Amb n) (n := ↑(⊤ : ℕ∞)) i
  exact ((contDiff_const.mul (((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    contDiff_const.mul ((hi i).inner ℝ (hi j))).div_const 2).add
      (ContDiff.sum fun i _ => contDiff_const.inner ℝ (hi i)))).neg)

theorem rotScore_contDiff (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (f : ι → ℝ) (A : RotationMatrix n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (rotScore (𝕜 := ℝ) β c g f A) := by
  change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ι → Amb n =>
    -(β * ((∑ x, ∑ y, c x y * (f x - f y) * ⟪rotationMap A (u x), u y⟫_ℝ) / 2 +
      ∑ x, f x * ⟪rotationMap A (u x), g x⟫_ℝ)))
  have hx (x : ι) := contDiff_apply (𝕜 := ℝ) (Amb n) (n := ↑(⊤ : ℕ∞)) x
  have hA (x : ι) := (rotationMap A).contDiff.comp (hx x)
  exact ((contDiff_const.mul (((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    contDiff_const.mul ((hA i).inner ℝ (hx j))).div_const 2).add
      (ContDiff.sum fun i _ => contDiff_const.mul ((hA i).inner ℝ contDiff_const)))).neg)

private theorem pairPotential_deriv (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (u v : ι → Amb n) :
    fderiv ℝ (pairPotential β c g) u v =
      -(β * ((∑ i, ∑ j, c i j * (⟪v i, u j⟫_ℝ + ⟪u i, v j⟫_ℝ)) / 2 +
        ∑ i, ⟪g i, v i⟫_ℝ)) := by
  let L (i : ι) (t : ℝ) := u i + t • v i
  have hL (i : ι) : HasDerivAt (L i) (v i) 0 := by
    simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add (u i)
  have h₁ (i j : ι) : HasDerivAt (fun t => c i j * ⟪L i t, L j t⟫_ℝ)
      (c i j * (⟪v i, u j⟫_ℝ + ⟪u i, v j⟫_ℝ)) 0 := by
    simpa [L, add_comm] using ((hL i).inner ℝ (hL j)).const_mul (c i j)
  have h₂ (i : ι) : HasDerivAt (fun t => ⟪g i, L i t⟫_ℝ) ⟪g i, v i⟫_ℝ 0 := by
    simpa [L] using (hasDerivAt_const (0 : ℝ) (g i)).inner ℝ (hL i)
  have ha := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun i _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun j _ => h₁ i j
  have hb := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun i _ => h₂ i
  exact (line_deriv _ ((pairPotential_contDiff β c g).differentiable (by simp)) u v).unique
    (((ha.div_const 2).add hb).const_mul β).neg

/-- Separate the contribution of the pair potential from that of the additional weight. -/
theorem fullScore_eq (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : (ι → Amb n) → ℝ) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (f : ι → ℝ) (A : RotationMatrix n) (hA : A.transpose = -A) (u : ι → Amb n) :
    (fullScore (pairPotential β c g + K) ((pairPotential_contDiff β c g).add hK) f A).toFun u =
      rotScore (𝕜 := ℝ) β c g f A u + fderiv ℝ K u (rotationField f A u) := by
  change fderiv ℝ (pairPotential β c g + K) u (rotationField f A u) = _
  rw [fderiv_add ((pairPotential_contDiff β c g).differentiable (by simp) u)
    (hK.differentiable (by simp) u), _root_.add_apply, pairPotential_deriv]
  simp only [rotationField_apply, real_inner_smul_left, real_inner_smul_right,
    rotScore, RCLike.ofReal_real_eq_id, id_eq]
  have hb (i j : ι) :
      c i j * (f i * ⟪rotationMap A (u i), u j⟫_ℝ + f j * ⟪u i, rotationMap A (u j)⟫_ℝ) =
      c i j * (f i - f j) * ⟪rotationMap A (u i), u j⟫_ℝ := by
    rw [rotationMap_skew hA]
    ring
  simp_rw [hb, real_inner_comm (rotationMap A _) (g _)]
  rfl

/-- The weight contribution to the score is local on the labels of the weight. -/
theorem weightScore_eq_of_eqOn (K : (ι → Amb n) → ℝ) (hK : Differentiable ℝ K)
    (P : Set ι) (hP : ∀ u v, Set.EqOn u v P → K u = K v)
    (f : ι → ℝ) (A : RotationMatrix n) {u v : ι → Amb n} (huv : Set.EqOn u v P) :
    fderiv ℝ K u (rotationField f A u) = fderiv ℝ K v (rotationField f A v) := by
  have h (t : ℝ) : K (u + t • rotationField f A u) = K (v + t • rotationField f A v) := by
    apply hP
    intro x hx
    simp only [Pi.add_apply, Pi.smul_apply, rotationField_apply, huv hx]
  exact (line_deriv K hK u _).unique
    ((line_deriv K hK v _).congr_of_eventuallyEq (.of_forall h))

/-- A profile vanishing on the weight's labels has zero weight score. -/
theorem weightScore_eq_zero (K : (ι → Amb n) → ℝ) (hK : Differentiable ℝ K)
    (P : Set ι) (hP : ∀ u v, Set.EqOn u v P → K u = K v)
    (f : ι → ℝ) (hf : ∀ x ∈ P, f x = 0) (A : RotationMatrix n) (u : ι → Amb n) :
    fderiv ℝ K u (rotationField f A u) = 0 := by
  have h (t : ℝ) : K (u + t • rotationField f A u) = K u := by
    apply hP
    intro x hx
    simp [rotationField_apply, hf x hx]
  exact (line_deriv K hK u _).unique
    ((hasDerivAt_const 0 (K u)).congr_of_eventuallyEq (.of_forall h))

/-- Away from the weight, or for a rotation vanishing on it, the gradient is the bond score. -/
theorem fullScore_deriv_frame_eq (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (K : (ι → Amb n) → ℝ) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (P : Set ι) (hP : ∀ u v, Set.EqOn u v P → K u = K v)
    (f : ι → ℝ) (A : RotationMatrix n) (hA : A.transpose = -A)
    (q : Config ι n) (x : ι) (i : Fin n) (hx : x ∉ P ∨ ∀ y ∈ P, f y = 0) :
    fderiv ℝ (fullScore (pairPotential β c g + K)
      ((pairPotential_contDiff β c g).add hK) f A).toFun (ambient q) (frame q (x, i)) =
      fderiv ℝ (rotScore (𝕜 := ℝ) β c g f A) (ambient q) (frame q (x, i)) := by
  classical
  let u := ambient q
  let v := frame q (x, i)
  let S := fullScore (pairPotential β c g + K)
    ((pairPotential_contDiff β c g).add hK) f A
  let b := fderiv ℝ K u (rotationField f A u)
  have hd := (line_deriv _ ((rotScore_contDiff β c g f A).differentiable (by simp)) u v).add_const b
  refine (line_deriv _ (S.smooth.differentiable (by simp)) u v).unique
    (hd.congr_of_eventuallyEq (.of_forall fun t => ?_))
  change S.toFun (u + t • v) = rotScore (𝕜 := ℝ) β c g f A (u + t • v) + b
  rw [show S.toFun (u + t • v) = _ from fullScore_eq β c g K hK f A hA _]
  congr 1
  rcases hx with hx | hf
  · apply weightScore_eq_of_eqOn K (hK.differentiable (by simp)) P hP
    intro y hy
    have hxy : y ≠ x := fun e => hx (e ▸ hy)
    simp [v, frame, ambFrame, Pi.single_eq_of_ne hxy]
  · rw [weightScore_eq_zero K (hK.differentiable (by simp)) P hP f hf A]
    exact (weightScore_eq_zero K (hK.differentiable (by simp)) P hP f hf A u).symm

end

end SigmaModel.ScreenEnergy



