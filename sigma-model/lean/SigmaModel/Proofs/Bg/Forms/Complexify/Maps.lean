module

public import SigmaModel.Statements.Bg.Forms.Complex

/-!
# Real-linear maps of square-integrable forms

For `Bg.FormComplexify.Stmt` (L416–L423, L5425).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.FormComplexify

open FormCalc

noncomputable section

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
variable {ι : Type*} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

/-- Apply a real-linear map coefficientwise to a Euclidean array. -/
def mapArray (L : 𝕜 →L[ℝ] 𝕜') : Arr 𝕜 ι n p →L[ℝ] Arr 𝕜' ι n p :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx ι n p => 𝕜')).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I => L.comp (PiLp.proj 2 _ I))

theorem mapArray_apply (L : 𝕜 →L[ℝ] 𝕜') (v : Arr 𝕜 ι n p) (I : Idx ι n p) :
    mapArray L v I = L (v I) := rfl

private theorem mapArray_mem (L : 𝕜 →L[ℝ] 𝕜') (q : Config ι n) (v : Arr 𝕜 ι n p)
    (hv : v ∈ fibre 𝕜 q p) : mapArray L v ∈ fibre 𝕜' q p := by
  classical
  obtain ⟨ha, ht⟩ := hv
  refine ⟨fun I k l hkl => ?_, fun I k x => ?_⟩
  · rw [mapArray_apply, mapArray_apply, ha I k l hkl, map_neg]
  · simp_rw [mapArray_apply, ← RCLike.real_smul_eq_coe_mul, ← map_smul, ← map_sum]
    have h := ht I k x
    simp_rw [← RCLike.real_smul_eq_coe_mul] at h
    rw [h, map_zero]

theorem mapLp_mem (L : 𝕜 →L[ℝ] 𝕜') (V : FormSp 𝕜 ν p) :
    (mapArray L).compLp V.val ∈ formSpace 𝕜' ν p := by
  change ∀ᵐ q ∂ν, (mapArray L).compLp V.val q ∈ fibre 𝕜' q p
  filter_upwards [(mapArray L).coeFn_compLp V.val, V.property] with q hq hv
  rw [hq]
  exact mapArray_mem L q _ hv

/-- Apply a real-linear scalar map to a class of forms. -/
def mapForm (L : 𝕜 →L[ℝ] 𝕜') (V : FormSp 𝕜 ν p) : FormSp 𝕜' ν p :=
  ⟨(mapArray (ι := ι) (n := n) (p := p) L).compLp V.val, mapLp_mem L V⟩

theorem mapForm_ae (L : 𝕜 →L[ℝ] 𝕜') (V : FormSp 𝕜 ν p) :
    ∀ᵐ q ∂ν, ∀ I, (mapForm L V).val q I = L (V.val q I) := by
  filter_upwards [(mapArray L).coeFn_compLp V.val] with q hq I
  exact congrArg (fun v : Arr 𝕜' ι n p => v I) hq

theorem continuous_mapForm (L : 𝕜 →L[ℝ] 𝕜') :
    Continuous (mapForm L : FormSp 𝕜 ν p → FormSp 𝕜' ν p) := by
  let M : Lp (Arr 𝕜 ι n p) 2 ν →L[ℝ] Lp (Arr 𝕜' ι n p) 2 ν :=
    (mapArray L).compLpL 2 ν
  exact (M.continuous.comp continuous_subtype_val).subtype_mk _

theorem form_ext {V W : FormSp 𝕜 ν p}
    (h : ∀ᵐ q ∂ν, ∀ I, V.val q I = W.val q I) : V = W := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h] with q hq
  exact WithLp.ofLp_injective 2 (funext hq)

theorem mapForm_add (L : 𝕜 →L[ℝ] 𝕜') (V W : FormSp 𝕜 ν p) :
    mapForm L (V + W) = mapForm L V + mapForm L W := by
  apply Subtype.ext
  exact map_add ((mapArray L).compLpL 2 ν) V.val W.val

theorem mapForm_zero (L : 𝕜 →L[ℝ] 𝕜') : mapForm L (0 : FormSp 𝕜 ν p) = 0 := by
  apply Subtype.ext
  let M : Lp (Arr 𝕜 ι n p) 2 ν →L[ℝ] Lp (Arr 𝕜' ι n p) 2 ν :=
    (mapArray L).compLpL 2 ν
  exact map_zero M

/-- Complexification by embedding two real fields and multiplying the second by `I`. -/
def combine (V : FormSp ℝ ν p × FormSp ℝ ν p) : FormSp ℂ ν p :=
  mapForm Complex.ofRealCLM V.1 + Complex.I • mapForm Complex.ofRealCLM V.2

theorem combine_ae (V : FormSp ℝ ν p × FormSp ℝ ν p) :
    ∀ᵐ q ∂ν, ∀ I, (combine V).val q I =
      (V.1.val q I : ℂ) + Complex.I * (V.2.val q I : ℂ) := by
  let A := mapForm Complex.ofRealCLM V.1
  let B := mapForm Complex.ofRealCLM V.2
  filter_upwards [mapForm_ae Complex.ofRealCLM V.1, mapForm_ae Complex.ofRealCLM V.2,
    Lp.coeFn_add A.val (Complex.I • B.val), Lp.coeFn_smul Complex.I B.val] with q ha hb hs hm I
  change (A.val + Complex.I • B.val) q I = _
  rw [hs]
  change A.val q I + (Complex.I • B.val) q I = _
  rw [hm]
  change A.val q I + Complex.I * B.val q I = _
  rw [show A.val q I = _ from ha I, show B.val q I = _ from hb I]
  rfl

theorem combine_re (V : FormSp ℝ ν p × FormSp ℝ ν p) :
    mapForm Complex.reCLM (combine V) = V.1 := by
  apply form_ext
  filter_upwards [mapForm_ae Complex.reCLM (combine V), combine_ae V] with q h hc I
  rw [h I, hc I]
  simp [Complex.mul_re]

theorem combine_im (V : FormSp ℝ ν p × FormSp ℝ ν p) :
    mapForm Complex.imCLM (combine V) = V.2 := by
  apply form_ext
  filter_upwards [mapForm_ae Complex.imCLM (combine V), combine_ae V] with q h hc I
  rw [h I, hc I]
  simp [Complex.mul_im]

theorem combine_parts (Z : FormSp ℂ ν p) :
    combine (mapForm Complex.reCLM Z, mapForm Complex.imCLM Z) = Z := by
  apply form_ext
  filter_upwards [combine_ae (mapForm Complex.reCLM Z, mapForm Complex.imCLM Z),
    mapForm_ae Complex.reCLM Z, mapForm_ae Complex.imCLM Z] with q h hr hi I
  rw [h I, hr I, hi I]
  exact (by rw [mul_comm Complex.I]; exact Complex.re_add_im _)

theorem combine_bijective : Function.Bijective
    (combine : FormSp ℝ ν p × FormSp ℝ ν p → FormSp ℂ ν p) := by
  refine ⟨fun V W h => Prod.ext ?_ ?_, fun Z => ⟨_, combine_parts Z⟩⟩
  · rw [← combine_re V, ← combine_re W, h]
  · rw [← combine_im V, ← combine_im W, h]

theorem combine_sub (V W : FormSp ℝ ν p × FormSp ℝ ν p) :
    combine (V - W) = combine V - combine W := by
  have hsub (u v : FormSp ℝ ν p) :
      mapForm Complex.ofRealCLM (u - v) =
        mapForm Complex.ofRealCLM u - mapForm Complex.ofRealCLM v := by
    apply Subtype.ext
    exact map_sub ((mapArray Complex.ofRealCLM).compLpL 2 ν) u.val v.val
  simp only [combine, Prod.fst_sub, Prod.snd_sub, hsub, smul_sub]
  abel

end
end SigmaModel.Bg.FormComplexify


