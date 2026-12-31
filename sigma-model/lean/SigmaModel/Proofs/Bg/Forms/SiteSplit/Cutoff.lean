module

public import SigmaModel.Statements.Bg.Forms.Mixed
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# SiteCutoff
Symmetric label multipliers on the exterior and adjoint graphs (L4827–L4833, L5785–L5789).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

namespace SiteCutoff

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

local notation "E" => (ι → Amb n)
local notation "𝒜" => Arr 𝕜 ι n p
local notation "𝓕" => FormSp 𝕜 ν p

private noncomputable def labelArray (Φ : (Fin p → ι) → ℝ) : 𝒜 →L[𝕜] 𝒜 :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Idx ι n p => 𝕜)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I => (Φ (labels I) : 𝕜) • PiLp.proj 2 _ I)

private theorem labelArray_apply (Φ : (Fin p → ι) → ℝ) (v : 𝒜) (I : Idx ι n p) :
    labelArray Φ v I = (Φ (labels I) : 𝕜) * v I := rfl

private theorem labelArray_mem (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (q : Config ι n) (v : 𝒜) (hv : v ∈ fibre 𝕜 q p) : labelArray Φ v ∈ fibre 𝕜 q p := by
  classical
  obtain ⟨ha, ht⟩ := hv
  refine ⟨fun I k l hkl => ?_, fun I k x => ?_⟩
  · rw [labelArray_apply, labelArray_apply, ha I k l hkl, mul_neg]
    have he : labels (I ∘ Equiv.swap k l) = labels I ∘ Equiv.swap k l := rfl
    rw [he, hΦ]
  · have he (i : Fin n) :
        labels (Function.update I k (x, i)) = Function.update (labels I) k x := by
      funext j
      by_cases hj : j = k <;> simp [labels, hj, Function.update_of_ne]
    simp_rw [labelArray_apply, he, mul_left_comm _ (↑(Φ _) : 𝕜), ← Finset.mul_sum]
    rw [ht I k x, mul_zero]

private noncomputable def labelLp (Φ : (Fin p → ι) → ℝ) : Lp 𝒜 2 ν →L[𝕜] Lp 𝒜 2 ν :=
  (labelArray Φ).compLpL 2 ν

private theorem labelLp_ae (Φ : (Fin p → ι) → ℝ) (V : Lp 𝒜 2 ν) :
    labelLp Φ V =ᵐ[ν] fun q => labelArray Φ (V q) := by
  let L : 𝒜 →L[𝕜] 𝒜 := labelArray Φ
  change L.compLp V =ᵐ[ν] fun q => L (V q)
  exact L.coeFn_compLp V

private noncomputable def labelForm (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l) : 𝓕 →L[𝕜] 𝓕 :=
  ((labelLp Φ).comp (formSpace 𝕜 ν p).subtypeL).codRestrict
    (formSpace 𝕜 ν p) fun V => by
      change ∀ᵐ q ∂ν, labelLp Φ V.val q ∈ fibre 𝕜 q p
      filter_upwards [labelLp_ae Φ V.val, V.property] with q hq hv
      exact hq ▸ labelArray_mem Φ hΦ q (V.val q) hv

private theorem labelForm_ae (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l) (V : 𝓕) :
    IsLabelMul Φ V (labelForm Φ hΦ V) := by
  filter_upwards [labelLp_ae Φ V.val] with q hq I
  exact (congrArg (fun v : 𝒜 => v I) hq).trans (labelArray_apply Φ _ I)

private theorem labelForm_eq {Φ : (Fin p → ι) → ℝ}
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l) {V W : 𝓕}
    (h : IsLabelMul Φ V W) : labelForm Φ hΦ V = W := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [labelForm_ae Φ hΦ V, h] with q hq hW
  exact PiLp.ext fun I => (hq I).trans (hW I).symm

private theorem inner_labelForm (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l) (V W : 𝓕) :
    ⟪labelForm Φ hΦ V, W⟫_𝕜 = ⟪V, labelForm Φ hΦ W⟫_𝕜 := by
  change ⟪labelLp Φ V.val, W.val⟫_𝕜 = ⟪V.val, labelLp Φ W.val⟫_𝕜
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [labelLp_ae Φ V.val, labelLp_ae Φ W.val] with q hq hq'
  rw [hq, hq']
  simp only [PiLp.inner_apply, RCLike.inner_apply, labelArray_apply, map_mul, RCLike.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def permuteLabels (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin p → ι) where
  toFun l := l ∘ σ
  invFun l := l ∘ σ.symm
  left_inv l := by funext k; simp
  right_inv l := by funext k; simp

local notation "Alt" => (E [⋀^Fin p]→L[ℝ] 𝕜)

private noncomputable def siteMultilinear (Φ : (Fin p → ι) → ℝ) (A : Alt) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => E) 𝕜 :=
  ∑ l : Fin p → ι, Φ l • A.toContinuousMultilinearMap.compContinuousLinearMap
    (fun k => speedMap (siteSpeed (l k)))

private theorem siteMultilinear_apply (Φ : (Fin p → ι) → ℝ) (A : Alt) (v : Fin p → E) :
    siteMultilinear Φ A v =
      ∑ l : Fin p → ι, Φ l • A (fun k => speedMap (siteSpeed (l k)) (v k)) := by
  classical
  simp [siteMultilinear]

private theorem siteMultilinear_alternating (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (A : Alt) (v : Fin p → E) (i j : Fin p) (hv : v i = v j) (hij : i ≠ j) :
    siteMultilinear Φ A v = 0 := by
  classical
  rw [siteMultilinear_apply]
  let σ := Equiv.swap i j
  let G (l : Fin p → ι) := Φ l • A (fun k => speedMap (siteSpeed (l k)) (v k))
  change ∑ l, G l = 0
  have hvs (k : Fin p) : v (σ k) = v k := by
    by_cases hi : k = i
    · simp [σ, hi, hv]
    by_cases hj : k = j
    · simp [σ, hj, hv]
    simp [σ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have he (l : Fin p → ι) : G (permuteLabels σ l) = -G l := by
    change Φ (l ∘ σ) • A (fun k => speedMap (siteSpeed (l (σ k))) (v k)) = -G l
    rw [hΦ]
    have hA := A.toAlternatingMap.map_swap
      (fun k => speedMap (siteSpeed (l k)) (v k)) (i := i) (j := j) hij
    change A ((fun k => speedMap (siteSpeed (l k)) (v k)) ∘ σ) = _ at hA
    have hcomp :
        (fun k => speedMap (siteSpeed (l k)) (v k)) ∘ σ =
          fun k => speedMap (siteSpeed (l (σ k))) (v k) :=
      funext fun k => congrArg (speedMap (siteSpeed (l (σ k)))) (hvs k)
    rw [hcomp] at hA
    rw [hA, smul_neg]
    rfl
  have hs := Equiv.sum_comp (permuteLabels σ) G
  simp only [he, Finset.sum_neg_distrib] at hs
  linear_combination (-1 / 2 : 𝕜) * hs

private noncomputable def siteAlternating (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l) : Alt →L[ℝ] Alt :=
  by
    classical
    let L : Alt →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin p => E) 𝕜 :=
      ∑ l : Fin p → ι, Φ l •
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun k => speedMap (n := n) (siteSpeed (l k)))).comp
            (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
    let M : Alt →ₗ[ℝ] Alt :=
      { toFun := fun A => ⟨siteMultilinear Φ A, siteMultilinear_alternating Φ hΦ A⟩
        map_add' := by
          intro A B
          ext v
          change siteMultilinear Φ (A + B) v = siteMultilinear Φ A v + siteMultilinear Φ B v
          simp only [siteMultilinear_apply, ContinuousAlternatingMap.add_apply, smul_add,
            Finset.sum_add_distrib]
        map_smul' := by
          intro r A
          ext v
          change siteMultilinear Φ (r • A) v = r • siteMultilinear Φ A v
          simp only [siteMultilinear_apply, ContinuousAlternatingMap.smul_apply,
            Finset.smul_sum, smul_comm (Φ _) r] }
    refine M.mkContinuous ‖L‖ fun A => ?_
    change ‖siteMultilinear Φ A‖ ≤ ‖L‖ * ‖A‖
    have h : siteMultilinear Φ A = L A := by
      ext v
      simp [siteMultilinear_apply, L]
    rw [h]
    exact L.le_opNorm A

private theorem siteAlternating_frame (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (A : Alt) (q : Config ι n) (I : Idx ι n p) :
    siteAlternating Φ hΦ A (frame q ∘ I) = Φ (labels I) • A (frame q ∘ I) := by
  classical
  change siteMultilinear Φ A (frame q ∘ I) = _
  rw [siteMultilinear_apply, Finset.sum_eq_single (labels I)]
  · simp [labels, speedMap_frame, siteSpeed, Function.comp_def]
  · intro l _ hl
    obtain ⟨k, hk⟩ : ∃ k, l k ≠ (I k).1 := by
      by_contra! h
      exact hl (funext h)
    have hz : (fun j => speedMap (siteSpeed (l j)) (frame q (I j))) k = 0 := by
      simp [speedMap_frame, siteSpeed, hk.symm]
    have he : A (fun j => speedMap (siteSpeed (l j)) (frame q (I j))) = 0 :=
      A.toContinuousMultilinearMap.map_coord_zero k hz
    rw [show A (fun j => speedMap (siteSpeed (l j)) ((frame q ∘ I) j)) = 0 from he, smul_zero]
  · simp

omit [Fintype ι] in
private theorem prepend_symmetric (x : ι) (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin (p + 1))) l, Φ (l ∘ σ) = Φ l) :
    ∀ (σ : Equiv.Perm (Fin p)) l, Φ (Fin.cons x (l ∘ σ)) = Φ (Fin.cons x l) := by
  intro σ l
  let σ' := (finSuccEquiv p).trans ((Equiv.optionCongr σ).trans (finSuccEquiv p).symm)
  have he : Fin.cons x l ∘ σ' = Fin.cons x (l ∘ σ) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [σ', Equiv.optionCongr]
    · simp [σ', Equiv.optionCongr]
  rw [← he, hΦ]

omit [Fintype ι] in
private theorem remove_label (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin (p + 1))) l, Φ (l ∘ σ) = Φ l)
    (l : Fin (p + 1) → ι) (k : Fin (p + 1)) :
    Φ (Fin.cons (l k) (fun j => l (k.succAbove j))) = Φ l := by
  let σ := (finSuccEquiv p).trans (finSuccEquiv' k).symm
  have he : l ∘ σ = Fin.cons (l k) (fun j => l (k.succAbove j)) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [σ]
    · simp [σ]
  rw [← he, hΦ]

private noncomputable def labelSmooth (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (a : Smooth 𝕜 ι n p) : Smooth 𝕜 ι n p :=
  ⟨siteAlternating Φ hΦ ∘ a.toFun, (siteAlternating Φ hΦ).contDiff.comp a.smooth⟩

private theorem labelSmooth_val (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    (a : Smooth 𝕜 ι n p) (q : Config ι n) (I : Idx ι n p) :
    (labelSmooth Φ hΦ a).val q I = Φ (labels I) • a.val q I :=
  siteAlternating_frame Φ hΦ (a.toFun (ambient q)) q I

private theorem labelSmooth_ext (x : ι) (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin (p + 1))) l, Φ (l ∘ σ) = Φ l)
    (a : Smooth 𝕜 ι n p) (q : Config ι n) (I : Idx ι n (p + 1)) :
    (labelSmooth (fun l => Φ (Fin.cons x l)) (prepend_symmetric x Φ hΦ) a).ext (siteSpeed x) q I =
      Φ (labels I) • a.ext (siteSpeed x) q I := by
  classical
  let Ψ := fun l => Φ (Fin.cons x l)
  let M : (E [⋀^Fin p]→L[ℝ] 𝕜) →L[ℝ] (E [⋀^Fin p]→L[ℝ] 𝕜) :=
    siteAlternating Ψ (prepend_symmetric x Φ hΦ)
  have hd : fderiv ℝ (M ∘ a.toFun) (ambient q) =
      M.comp (fderiv ℝ a.toFun (ambient q)) :=
    (M.hasFDerivAt.comp (ambient q) (a.smooth.differentiable (by simp) _).hasFDerivAt).fderiv
  let c := labelSmooth Ψ (prepend_symmetric x Φ hΦ) a
  have hd' : fderiv ℝ c.toFun (ambient q) = M.comp (fderiv ℝ a.toFun (ambient q)) := hd
  change c.ext (siteSpeed x) q I = _
  simp only [Smooth.ext, Finset.smul_sum]
  rw [hd']
  simp only [ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : (I k).1 = x
  · have hM := siteAlternating_frame Ψ (prepend_symmetric x Φ hΦ)
      (fderiv ℝ a.toFun (ambient q) (frame q (I k))) q (I ∘ k.succAbove)
    let v := fun l => frame q (I (k.succAbove l))
    let D := fderiv ℝ a.toFun (ambient q) (frame q (I k))
    change M D v = Ψ (labels (I ∘ k.succAbove)) • D v at hM
    have hΨ : Ψ (labels (I ∘ k.succAbove)) = Φ (labels I) := by
      change Φ (Fin.cons x (fun l => labels I (k.succAbove l))) = _
      rw [← hk]
      exact remove_label Φ hΦ (labels I) k
    change _ * M D v = Φ (labels I) • (_ * D v)
    rw [hM, hΨ, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]
    ring
  · simp [siteSpeed, hk]

private theorem labelClass (Φ : (Fin p → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin p)) l, Φ (l ∘ σ) = Φ l)
    {V W : 𝓕} {v w : Config ι n → Idx ι n p → 𝕜}
    (hv : IsClass V v) (hw : IsClass W w)
    (he : ∀ q I, w q I = Φ (labels I) • v q I) :
    labelForm Φ hΦ V = W := by
  apply labelForm_eq hΦ
  filter_upwards [hv, hw] with q hV hW I
  change W.val q I = (Φ (labels I) : 𝕜) * V.val q I
  rw [show W.val q = arr (w q) from hW, show V.val q = arr (v q) from hV]
  simp only [arr, WithLp.ofLp_toLp, he, RCLike.real_smul_eq_coe_mul]
  ring

private theorem labelGraph [IsFiniteMeasure ν] (x : ι) (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin (p + 1))) l, Φ (l ∘ σ) = Φ l)
    (P : WithLp 2 (𝓕 × FormSp 𝕜 ν (p + 1))) (hP : P ∈ extGraph 𝕜 ν (siteSpeed x) p) :
    WithLp.toLp 2 (labelForm (fun l => Φ (Fin.cons x l)) (prepend_symmetric x Φ hΦ) P.fst,
      labelForm Φ hΦ P.snd) ∈ extGraph 𝕜 ν (siteSpeed x) p := by
  let F := FormSp 𝕜 ν (p + 1)
  let Ψ := fun l => Φ (Fin.cons x l)
  let L : 𝓕 →L[𝕜] 𝓕 := labelForm Ψ (prepend_symmetric x Φ hΦ)
  let M : F →L[𝕜] F := labelForm Φ hΦ
  let J := (WithLp.prodContinuousLinearEquiv 2 𝕜 𝓕 F).symm.toContinuousLinearMap
  let A := J.comp ((L.comp (WithLp.fstL 2 𝕜 𝓕 F)).prod (M.comp (WithLp.sndL 2 𝕜 𝓕 F)))
  let G := extGraph 𝕜 ν (siteSpeed x) p
  let K := G.comap A.toLinearMap
  have hK : IsClosed (K : Set (WithLp 2 (𝓕 × F))) :=
    (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  suffices hle : G ≤ K from hle hP
  apply Submodule.topologicalClosure_minimal _ _ hK
  apply Submodule.span_le.mpr
  rintro Q ⟨a, ha, hda⟩
  let c := labelSmooth Ψ (prepend_symmetric x Φ hΦ) a
  obtain ⟨hcv, hcd, hcg⟩ := (SmoothFormClass.proof 𝕜 ι n p c (siteSpeed x)).2.2 ν
  have hl : L Q.fst = cls ν c.val :=
    labelClass Ψ (prepend_symmetric x Φ hΦ) ha hcv (labelSmooth_val Ψ _ a)
  have hm : M Q.snd = cls ν (c.ext (siteSpeed x)) :=
    labelClass Φ hΦ hda hcd (labelSmooth_ext x Φ hΦ a)
  change WithLp.toLp 2 (L Q.fst, M Q.snd) ∈ G
  rw [hl, hm]
  exact hcg

private theorem labelAdjoint [IsFiniteMeasure ν] (x : ι) (Φ : (Fin (p + 1) → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin (p + 1))) l, Φ (l ∘ σ) = Φ l)
    (V : FormSp 𝕜 ν (p + 1)) (f : 𝓕) (h : GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V f) :
    GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) (labelForm Φ hΦ V)
      (labelForm (fun l => Φ (Fin.cons x l)) (prepend_symmetric x Φ hΦ) f) := by
  intro P hP
  let Ψ := fun l => Φ (Fin.cons x l)
  let fP : 𝓕 := labelForm Ψ (prepend_symmetric x Φ hΦ) P.fst
  let VP : FormSp 𝕜 ν (p + 1) := labelForm Φ hΦ P.snd
  have hG := labelGraph x Φ hΦ P hP
  have hE := h (WithLp.toLp 2 (fP, VP)) hG
  change ⟪f, fP⟫_𝕜 = ⟪V, VP⟫_𝕜 at hE
  exact (inner_labelForm Ψ (prepend_symmetric x Φ hΦ) f P.fst).trans
    (hE.trans (inner_labelForm Φ hΦ V P.snd).symm)

end SiteCutoff

open SiteCutoff in
theorem SiteCutoff.proof : SiteCutoff.Stmt := by
  intro 𝕜 _ ι _ n p ν _ x Φ hΦ V V' f f' hV hf
  have hV' := labelForm_eq hΦ hV
  have hf' := labelForm_eq (prepend_symmetric x Φ hΦ) hf
  rw [← hf', ← hV']
  exact ⟨labelAdjoint x Φ hΦ V f, fun h =>
    labelGraph x Φ hΦ (WithLp.toLp 2 (f, V)) h⟩

end SigmaModel.Bg
