module

public import SigmaModel.Statements.Bg.Forms.Complex
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-!
# Change of site speeds

Proof of `Bg.ExtGraphSpeeds` for the slot multipliers in L5735 and L5799.
-/

public section

open MeasureTheory ContinuousAlternatingMap
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

namespace ExtGraphSpeeds

noncomputable section

variable {ι 𝕜 : Type} [Fintype ι] [RCLike 𝕜] {n p : ℕ}
variable {ν : Measure (Config ι n)}

private def slotSpeed (c : ι → ℝ) (I : Idx ι n p) : ℝ :=
  ∏ k, c (I k).1

private def scaleSmooth (c : ι → ℝ) (a : Smooth 𝕜 ι n p) : Smooth 𝕜 ι n p :=
  ⟨compContinuousLinearMapCLM (speedMap c) ∘ a.toFun,
    (compContinuousLinearMapCLM (speedMap c)).contDiff.comp a.smooth⟩

omit [Fintype ι] in
private theorem scaleSmooth_eval (c : ι → ℝ)
    (A : (ι → Amb n) [⋀^Fin p]→L[ℝ] 𝕜) (q : Config ι n) (I : Idx ι n p) :
    compContinuousLinearMapCLM (speedMap c) A (frame q ∘ I) =
      (slotSpeed c I : 𝕜) * A (frame q ∘ I) := by
  rw [compContinuousLinearMapCLM_apply, compContinuousLinearMap_apply]
  change A (fun k => speedMap c (frame q (I k))) = _
  simp_rw [speedMap_frame]
  exact (A.map_smul_univ (fun k => c (I k).1) (frame q ∘ I)).trans
    (RCLike.real_smul_eq_coe_mul _ _)

private theorem scaleSmooth_val (c : ι → ℝ) (a : Smooth 𝕜 ι n p)
    (q : Config ι n) (I : Idx ι n p) :
    (scaleSmooth c a).val q I = (slotSpeed c I : 𝕜) * a.val q I :=
  scaleSmooth_eval c _ q I

private theorem scaleSmooth_ext (c u : ι → ℝ) (a : Smooth 𝕜 ι n p)
    (q : Config ι n) (J : Idx ι n (p + 1)) :
    (scaleSmooth c a).ext (fun x => c x * u x) q J =
      (slotSpeed c J : 𝕜) * a.ext u q J := by
  let L := compContinuousLinearMapCLM (F := 𝕜) (ι := Fin p) (speedMap (n := n) c)
  have hder : fderiv ℝ (scaleSmooth c a).toFun (ambient q) =
      L.comp (fderiv ℝ a.toFun (ambient q)) :=
    (L.hasFDerivAt.comp _ (a.smooth.differentiable (by simp) _).hasFDerivAt).fderiv
  rw [Smooth.ext, Smooth.ext, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hder]
  change _ * (L (fderiv ℝ a.toFun (ambient q) (frame q (J k))))
      (frame q ∘ (J ∘ k.succAbove)) = _
  rw [scaleSmooth_eval, show slotSpeed c J = c (J k).1 * slotSpeed c (J ∘ k.succAbove) from
    Fin.prod_univ_succAbove (fun j => c (J j).1) k]
  push_cast
  simp only [Function.comp_def]
  ring

private def scaleArray (c : ι → ℝ) : Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n p :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Idx ι n p => 𝕜)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I => (slotSpeed c I : 𝕜) • PiLp.proj 2 _ I)

private theorem scaleArray_apply (c : ι → ℝ) (v : Arr 𝕜 ι n p) (I : Idx ι n p) :
    scaleArray c v I = (slotSpeed c I : 𝕜) * v I := rfl

private theorem scaleArray_mem (c : ι → ℝ) (q : Config ι n) (v : Arr 𝕜 ι n p)
    (hv : v ∈ fibre 𝕜 q p) : scaleArray c v ∈ fibre 𝕜 q p := by
  classical
  obtain ⟨ha, ht⟩ := hv
  refine ⟨fun I k l hkl => ?_, fun I k x => ?_⟩
  · rw [scaleArray_apply, scaleArray_apply, ha I k l hkl, mul_neg]
    have he : slotSpeed c (I ∘ Equiv.swap k l) = slotSpeed c I :=
      Equiv.prod_comp (Equiv.swap k l) (fun j => c (I j).1)
    rw [he]
  · have he (i : Fin n) :
        slotSpeed c (Function.update I k (x, i)) =
          ∏ j, c ((Function.update (fun m => (I m).1) k x) j) := by
      unfold slotSpeed
      congr 1
      funext j
      by_cases hj : j = k
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    simp_rw [scaleArray_apply, he, mul_left_comm _ (↑(∏ j,
      c ((Function.update (fun m => (I m).1) k x) j)) : 𝕜), ← Finset.mul_sum]
    rw [ht I k x, mul_zero]

private def scaleLp (c : ι → ℝ) : Lp (Arr 𝕜 ι n p) 2 ν →L[𝕜] Lp (Arr 𝕜 ι n p) 2 ν :=
  (scaleArray (𝕜 := 𝕜) (n := n) (p := p) c).compLpL 2 ν

private theorem scaleLp_ae (c : ι → ℝ) (V : Lp (Arr 𝕜 ι n p) 2 ν) :
    scaleLp c V =ᵐ[ν] fun q => scaleArray c (V q) :=
  (scaleArray (𝕜 := 𝕜) (n := n) (p := p) c).coeFn_compLp V

private theorem scaleLp_mem (c : ι → ℝ) (V : FormSp 𝕜 ν p) :
    scaleLp c V.val ∈ formSpace 𝕜 ν p := by
  have hV : ∀ᵐ q ∂ν, V.val q ∈ fibre 𝕜 q p := V.property
  change ∀ᵐ q ∂ν, scaleLp c V.val q ∈ fibre 𝕜 q p
  filter_upwards [scaleLp_ae c V.val, hV] with q hq hVq
  rw [hq]
  exact scaleArray_mem c q (V.val q) hVq

private def scaleForm (c : ι → ℝ) : FormSp 𝕜 ν p →L[𝕜] FormSp 𝕜 ν p :=
  ((scaleLp c).comp (formSpace 𝕜 ν p).subtypeL).codRestrict
    (formSpace 𝕜 ν p) (scaleLp_mem c)

private theorem scaleForm_ae (c : ι → ℝ) (V : FormSp 𝕜 ν p) :
    IsLabelMul (fun l => ∏ k, c (l k)) V (scaleForm c V) := by
  filter_upwards [scaleLp_ae c V.val] with q hq I
  exact (congrArg (fun v : Arr 𝕜 ι n p => v I) hq).trans (scaleArray_apply c _ I)

private theorem scaleForm_unique (c : ι → ℝ) {V V' : FormSp 𝕜 ν p}
    (h : IsLabelMul (fun l => ∏ k, c (l k)) V V') : scaleForm c V = V' := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [scaleForm_ae c V, h] with q h₁ h₂
  exact WithLp.ofLp_injective 2 (funext fun I => (h₁ I).trans (h₂ I).symm)

private theorem scaleForm_inverse (c : ι → ℝ) (hc : ∀ x, c x ≠ 0)
    (V : FormSp 𝕜 ν p) : scaleForm (fun x => (c x)⁻¹) (scaleForm c V) = V := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [scaleForm_ae c V, scaleForm_ae (fun x => (c x)⁻¹) (scaleForm c V)]
    with q h₁ h₂
  apply WithLp.ofLp_injective 2
  funext I
  change _ = V.val q I
  rw [h₂ I, h₁ I, ← mul_assoc, Finset.prod_inv_distrib, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun k _ => hc (labels I k))]
  simp

private theorem scaleClass (c : ι → ℝ) (a : Smooth 𝕜 ι n p)
    [IsFiniteMeasure ν] : scaleForm c (cls ν a.val) = cls ν (scaleSmooth c a).val := by
  apply scaleForm_unique c
  have ha := ((SmoothFormClass.proof 𝕜 ι n p a c).2.2 ν).1
  have hb := ((SmoothFormClass.proof 𝕜 ι n p (scaleSmooth c a) c).2.2 ν).1
  filter_upwards [ha, hb] with q hq hq' I
  change (cls ν (scaleSmooth c a).val).val q I =
    (slotSpeed c I : 𝕜) * (cls ν a.val).val q I
  rw [show (cls ν a.val).val q = arr (a.val q) from hq,
    show (cls ν (scaleSmooth c a).val).val q = arr ((scaleSmooth c a).val q) from hq']
  change _ * (scaleSmooth c a).val q I = _ * (_ * a.val q I)
  rw [scaleSmooth_val, mul_left_comm]

private theorem scaleGraph (c u : ι → ℝ) [IsFiniteMeasure ν]
    (P : WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))) (hP : P ∈ extGraph 𝕜 ν u p) :
    WithLp.toLp 2 (scaleForm c P.fst, scaleForm c P.snd) ∈
      extGraph 𝕜 ν (fun x => c x * u x) p := by
  let E := FormSp 𝕜 ν p
  let F := FormSp 𝕜 ν (p + 1)
  let J := (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap
  let A := J.comp (((scaleForm c : E →L[𝕜] E).comp (WithLp.fstL 2 𝕜 E F)).prod
    ((scaleForm c : F →L[𝕜] F).comp (WithLp.sndL 2 𝕜 E F)))
  let G := extGraph 𝕜 ν (fun x => c x * u x) p
  let K := G.comap A.toLinearMap
  have hK : IsClosed (K : Set (WithLp 2 (E × F))) :=
    (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  suffices hle : extGraph 𝕜 ν u p ≤ K from hle hP
  apply Submodule.topologicalClosure_minimal _ _ hK
  apply Submodule.span_le.mpr
  rintro P ⟨a, ha, hda⟩
  obtain ⟨hs, hds, -⟩ := (SmoothFormClass.proof 𝕜 ι n p a u).2.2 ν
  have he : P.fst = cls ν a.val := Subtype.ext (Lp.ext (ha.trans hs.symm))
  have hde : P.snd = cls ν (a.d u).val := by
    rw [a.val_d]
    exact Subtype.ext (Lp.ext (hda.trans hds.symm))
  change WithLp.toLp 2 (scaleForm c P.fst, scaleForm c P.snd) ∈ G
  rw [he, hde, scaleClass, scaleClass]
  have hval : (scaleSmooth c (a.d u)).val = (scaleSmooth c a).ext (fun x => c x * u x) := by
    funext q I
    rw [scaleSmooth_val, scaleSmooth_ext, a.val_d]
  rw [hval]
  exact ((SmoothFormClass.proof 𝕜 ι n p (scaleSmooth c a) _).2.2 ν).2.2

private theorem scaleGraph_iff (c : ι → ℝ) (hc : ∀ x, c x ≠ 0) [IsFiniteMeasure ν]
    (V : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1)) :
    WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν (fun _ => 1) p ↔
      WithLp.toLp 2 (scaleForm c V, scaleForm c T) ∈ extGraph 𝕜 ν c p := by
  constructor
  · intro h
    simpa only [mul_one, WithLp.toLp_fst, WithLp.toLp_snd] using
      scaleGraph c (fun _ => 1) _ h
  · intro h
    have h' := scaleGraph (fun x => (c x)⁻¹) c _ h
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd, scaleForm_inverse c hc,
      show (fun x => (c x)⁻¹ * c x) = fun _ => 1 from
        funext fun x => inv_mul_cancel₀ (hc x)] using h'

private theorem inner_scaleArray (c : ι → ℝ) (V W : Arr 𝕜 ι n p) :
    ⟪scaleArray c V, W⟫_𝕜 = ⟪V, scaleArray c W⟫_𝕜 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, scaleArray_apply, map_mul, RCLike.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem inner_scaleForm (c : ι → ℝ) (V W : FormSp 𝕜 ν p) :
    ⟪scaleForm c V, W⟫_𝕜 = ⟪V, scaleForm c W⟫_𝕜 := by
  change ⟪scaleLp c V.val, W.val⟫_𝕜 = ⟪V.val, scaleLp c W.val⟫_𝕜
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scaleLp_ae c V.val, scaleLp_ae c W.val] with q hq hq'
  rw [hq, hq', inner_scaleArray]

private theorem scaleAdjoint_iff (c : ι → ℝ) (hc : ∀ x, c x ≠ 0) [IsFiniteMeasure ν]
    (V : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1)) :
    GraphAdjoint (extGraph 𝕜 ν c p) T V ↔
      GraphAdjoint (extGraph 𝕜 ν (fun _ => 1) p) (scaleForm c T) (scaleForm c V) := by
  constructor
  · intro h P hP
    rw [inner_scaleForm, inner_scaleForm]
    apply h (WithLp.toLp 2 (scaleForm c P.fst, scaleForm c P.snd))
    exact (scaleGraph_iff c hc P.fst P.snd).1 hP
  · intro h P hP
    let d (x : ι) := (c x)⁻¹
    have hV : scaleForm c (scaleForm d P.fst) = P.fst := by
      simpa only [d, inv_inv] using scaleForm_inverse d (fun x => inv_ne_zero (hc x)) P.fst
    have hT : scaleForm c (scaleForm d P.snd) = P.snd := by
      simpa only [d, inv_inv] using scaleForm_inverse d (fun x => inv_ne_zero (hc x)) P.snd
    have hp := (scaleGraph_iff c hc (scaleForm d P.fst) (scaleForm d P.snd)).2
      (by rw [hV, hT]; exact hP)
    have he := h _ hp
    change ⟪scaleForm c V, scaleForm d P.fst⟫_𝕜 =
      ⟪scaleForm c T, scaleForm d P.snd⟫_𝕜 at he
    rwa [inner_scaleForm, inner_scaleForm, hV, hT] at he

end

end ExtGraphSpeeds

theorem ExtGraphSpeeds.proof : ExtGraphSpeeds.Stmt := by
  intro 𝕜 _ ι _ n p ν _ w hw V V' T T' hV hT
  rw [← ExtGraphSpeeds.scaleForm_unique w hV, ← ExtGraphSpeeds.scaleForm_unique w hT]
  exact ⟨ExtGraphSpeeds.scaleGraph_iff w hw V T, ExtGraphSpeeds.scaleAdjoint_iff w hw V T⟩

end SigmaModel.Bg
