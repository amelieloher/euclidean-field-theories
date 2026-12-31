module

public import SigmaModel.Proofs.Bg.Forms.Complexify.Maps

/-!
# Complexification of the closed exterior derivative graph

For `Bg.FormComplexify.Stmt` (L228–L241, L5425).
-/

public section

open MeasureTheory ContinuousAlternatingMap
namespace SigmaModel.Bg.FormComplexify

open FormCalc

noncomputable section

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
variable {ι : Type*} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

private def postcompose (L : 𝕜 →L[ℝ] 𝕜') (a : Smooth 𝕜 ι n p) : Smooth 𝕜' ι n p :=
  ⟨(ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ _ _ _ _) L ∘ a.toFun,
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ _ _ _ _) L).contDiff.comp a.smooth⟩

private theorem postcompose_val (L : 𝕜 →L[ℝ] 𝕜') (a : Smooth 𝕜 ι n p)
    (q : Config ι n) (I : Idx ι n p) :
    (postcompose L a).val q I = L (a.val q I) := rfl

omit [Fintype ι] in
private theorem cast_signed_weight (K : Type*) [RCLike K] (k : ℕ) (v : ℝ) :
    (((-1 : ℝ) ^ k * v : ℝ) : K) = (-1 : K) ^ k * (v : K) := by
  simp only [RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_neg, RCLike.ofReal_one]

private theorem postcompose_ext (L : 𝕜 →L[ℝ] 𝕜') (a : Smooth 𝕜 ι n p)
    (w : ι → ℝ) (q : Config ι n) (J : Idx ι n (p + 1)) :
    (postcompose L a).ext w q J = L (a.ext w q J) := by
  let M := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ
    (ι → Amb n) 𝕜 𝕜' (Fin p)) L
  have hd : fderiv ℝ (postcompose L a).toFun (ambient q) =
      M.comp (fderiv ℝ a.toFun (ambient q)) :=
    (M.hasFDerivAt.comp _ (a.smooth.differentiable (by simp) _).hasFDerivAt).fderiv
  rw [Smooth.ext, Smooth.ext, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hd]
  change _ * _ * L (fderiv ℝ a.toFun (ambient q) (frame q (J k))
    (fun l => frame q (J (k.succAbove l)))) = _
  rw [← cast_signed_weight 𝕜, ← cast_signed_weight 𝕜']
  simp only [← RCLike.real_smul_eq_coe_mul, map_smul]

private theorem map_generator (L : 𝕜 →L[ℝ] 𝕜') (w : ι → ℝ)
    (P : WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))) (a : Smooth 𝕜 ι n p)
    (ha : P.fst.val =ᵐ[ν] fun q => arr (a.val q))
    (ht : P.snd.val =ᵐ[ν] fun q => arr (a.ext w q)) :
    WithLp.toLp 2 (mapForm L P.fst, mapForm L P.snd) ∈ extGraph 𝕜' ν w p := by
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨postcompose L a, ?_, ?_⟩
  · filter_upwards [ha, mapForm_ae L P.fst] with q hq hL
    apply PiLp.ext
    intro I
    simp only [WithLp.toLp_fst]
    rw [hL I, hq]
    change L (_ * _) = _ * (postcompose L a).val q I
    rw [postcompose_val]
    simp only [← RCLike.real_smul_eq_coe_mul, map_smul]
  · filter_upwards [ht, mapForm_ae L P.snd] with q hq hL
    apply PiLp.ext
    intro I
    simp only [WithLp.toLp_snd]
    rw [hL I, hq]
    change L (_ * _) = _ * (postcompose L a).ext w q I
    rw [postcompose_ext]
    simp only [← RCLike.real_smul_eq_coe_mul, map_smul]

private theorem map_smul_source (L : 𝕜 →L[ℝ] 𝕜') (c : 𝕜) (V : FormSp 𝕜 ν p) :
    mapForm L (c • V) = mapForm (L.comp (c • ContinuousLinearMap.id ℝ 𝕜)) V := by
  apply form_ext
  filter_upwards [mapForm_ae L (c • V),
    mapForm_ae (L.comp (c • ContinuousLinearMap.id ℝ 𝕜)) V,
    Lp.coeFn_smul c V.val] with q ha hb hc I
  rw [ha I, hb I]
  change L ((c • V.val) q I) = L (c * V.val q I)
  rw [hc]
  rfl

private theorem map_span (w : ι → ℝ)
    (P : WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)))
    (hP : P ∈ Submodule.span 𝕜 {P | ∃ a : Smooth 𝕜 ι n p,
      P.fst.val =ᵐ[ν] (fun q => arr (a.val q)) ∧
      P.snd.val =ᵐ[ν] fun q => arr (a.ext w q)}) :
    ∀ L : 𝕜 →L[ℝ] 𝕜',
      WithLp.toLp 2 (mapForm L P.fst, mapForm L P.snd) ∈ extGraph 𝕜' ν w p := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a, ha, ht⟩ := hP
    exact fun L => map_generator L w P a ha ht
  | zero =>
    intro L
    rw [WithLp.zero_fst, WithLp.zero_snd, mapForm_zero, mapForm_zero]
    exact (extGraph 𝕜' ν w p).zero_mem
  | add P Q _ _ hP hQ =>
    intro L
    rw [WithLp.add_fst, WithLp.add_snd, mapForm_add, mapForm_add]
    exact (extGraph 𝕜' ν w p).add_mem (hP L) (hQ L)
  | smul c P _ hP =>
    intro L
    simpa only [WithLp.smul_fst, WithLp.smul_snd, map_smul_source] using
      hP (L.comp (c • ContinuousLinearMap.id ℝ 𝕜))

/-- Real-linear coefficient maps preserve the closed exterior derivative graph. -/
theorem map_graph (L : 𝕜 →L[ℝ] 𝕜') (w : ι → ℝ)
    (P : WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)))
    (hP : P ∈ extGraph 𝕜 ν w p) :
    WithLp.toLp 2 (mapForm L P.fst, mapForm L P.snd) ∈ extGraph 𝕜' ν w p := by
  let f (P : WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))) :=
    WithLp.toLp 2 (mapForm L P.fst, mapForm L P.snd)
  have hf : Continuous f := by
    apply (WithLp.prod_continuous_toLp 2 _ _).comp
    exact (continuous_mapForm L |>.comp (WithLp.continuous_fst 2 _ _)).prodMk
      (continuous_mapForm L |>.comp (WithLp.continuous_snd 2 _ _))
  have hc : IsClosed (f ⁻¹' (extGraph 𝕜' ν w p : Set _)) :=
    (Submodule.isClosed_topologicalClosure _).preimage hf
  change P ∈ f ⁻¹' (extGraph 𝕜' ν w p : Set _)
  apply hc.closure_subset
  refine closure_mono ?_ hP
  intro Q hQ
  exact map_span w Q hQ L

theorem combine_graph (w : ι → ℝ) (V : FormSp ℝ ν p × FormSp ℝ ν p)
    (T : FormSp ℝ ν (p + 1) × FormSp ℝ ν (p + 1)) :
    (WithLp.toLp 2 (combine V, combine T) ∈ extGraph ℂ ν w p ↔
      WithLp.toLp 2 (V.1, T.1) ∈ extGraph ℝ ν w p ∧
      WithLp.toLp 2 (V.2, T.2) ∈ extGraph ℝ ν w p) := by
  constructor
  · intro h
    exact ⟨by simpa only [WithLp.toLp_fst, WithLp.toLp_snd, combine_re] using
      map_graph Complex.reCLM w _ h,
      by simpa only [WithLp.toLp_fst, WithLp.toLp_snd, combine_im] using
        map_graph Complex.imCLM w _ h⟩
  · rintro ⟨h₁, h₂⟩
    have ha := map_graph Complex.ofRealCLM w _ h₁
    have hb := map_graph Complex.ofRealCLM w _ h₂
    exact (extGraph ℂ ν w p).add_mem ha ((extGraph ℂ ν w p).smul_mem Complex.I hb)

end
end SigmaModel.Bg.FormComplexify

