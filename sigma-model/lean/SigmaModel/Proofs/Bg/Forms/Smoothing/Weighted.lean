module

public import SigmaModel.Proofs.Bg.Forms.Smoothing.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The bounded density correction in `FormSmoothing` (L228–L241 and L5735). -/

public section

open MeasureTheory Filter SigmaModel.FormCalc
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg.FormSmoothing

noncomputable section

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}

private def scale (f : (ι → Amb n) → ℝ) (hf : ContDiff ℝ smoothOrder f)
    (a : Smooth 𝕜 ι n p) : Smooth 𝕜 ι n p :=
  ⟨fun u => f u • a.toFun u, hf.smul a.smooth⟩

private theorem scale_val (f : (ι → Amb n) → ℝ) (hf : ContDiff ℝ smoothOrder f)
    (a : Smooth 𝕜 ι n p) (q : Config ι n) (I : Idx ι n p) :
    (scale f hf a).val q I = f (ambient q) • a.val q I := rfl

private theorem scale_ext (f : (ι → Amb n) → ℝ) (hf : ContDiff ℝ smoothOrder f)
    (a : Smooth 𝕜 ι n p) (w : ι → ℝ) (q : Config ι n) (J : Idx ι n (p + 1)) :
    (scale f hf a).ext w q J =
      f (ambient q) • a.ext w q J +
      ∑ k : Fin (p + 1), (-1 : 𝕜) ^ (k : ℕ) * (w (J k).1 : 𝕜) *
        (fderiv ℝ f (ambient q) (frame q (J k)) • a.val q (J ∘ k.succAbove)) := by
  have hd := (hf.differentiable (by simp) (ambient q)).hasFDerivAt.smul
    (a.smooth.differentiable (by simp) (ambient q)).hasFDerivAt
  have hd' : fderiv ℝ (fun u => f u • a.toFun u) (ambient q) = _ := hd.fderiv
  simp only [Smooth.ext, scale, hd', _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    RCLike.real_smul_eq_coe_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Smooth.val, Smooth.coeff, Function.comp_apply, frame]
  ring

private def density (U : (ι → Amb n) → ℝ) (q : Config ι n) : ℝ :=
  Real.exp (-U (ambient q))

private theorem density_smooth {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U) :
    ContDiff ℝ smoothOrder (fun u => Real.exp (-U u)) := hU.neg.exp

private theorem deriv_density {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U)
    (u v : ι → Amb n) :
    fderiv ℝ (fun u => Real.exp (-U u)) u v = -Real.exp (-U u) * fderiv ℝ U u v := by
  have hd := ((hU.differentiable (by simp) u).hasFDerivAt.neg.exp).fderiv
  change fderiv ℝ (fun x => Real.exp (-U x)) u = _ at hd
  rw [hd]
  simp

private theorem scale_density_surj {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ smoothOrder U) :
    Function.Surjective (scale (𝕜 := 𝕜) (p := p) _ (density_smooth hU)) := by
  intro a
  refine ⟨scale _ hU.exp a, ?_⟩
  suffices he : (scale _ (density_smooth hU) (scale _ hU.exp a)).toFun = a.toFun by
    generalize scale _ (density_smooth hU) (scale _ hU.exp a) = b at he ⊢
    cases a
    cases b
    cases he
    rfl
  funext u
  change Real.exp (-U u) • Real.exp (U u) • a.toFun u = a.toFun u
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

private theorem graphAdjoint_smooth {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (w : ι → ℝ) (v : FormSp 𝕜 ν p) (t : FormSp 𝕜 ν (p + 1)) :
    GraphAdjoint (extGraph 𝕜 ν w p) t v ↔
      ∀ a : Smooth 𝕜 ι n p, ⟪v, cls ν a.val⟫_𝕜 = ⟪t, cls ν (a.ext w)⟫_𝕜 := by
  constructor
  · intro h a
    exact h _ (((SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν).2.2)
  · intro h
    let L := (innerSL 𝕜 v).comp (WithLp.fstL 2 𝕜 _ _) -
      (innerSL 𝕜 t).comp (WithLp.sndL 2 𝕜 _ _)
    have hc : IsClosed (L.ker : Set (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)))) :=
      L.isClosed_ker
    suffices hs : extGraph 𝕜 ν w p ≤ L.ker by
      intro x hx
      exact sub_eq_zero.mp (hs hx)
    apply Submodule.topologicalClosure_minimal _ _ hc
    apply Submodule.span_le.2
    rintro x ⟨a, h₁, h₂⟩
    obtain ⟨h₃, h₄, -⟩ := (SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
    change ⟪v, x.fst⟫_𝕜 - ⟪t, x.snd⟫_𝕜 = 0
    rw [show x.fst = cls ν a.val from Subtype.ext (Lp.ext (h₁.trans h₃.symm)),
      show x.snd = cls ν (a.ext w) from Subtype.ext (Lp.ext (h₂.trans h₄.symm)), h a, sub_self]

private def wedgeCoeff (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (q : Config ι n) (J : Idx ι n (p + 1)) (k : Fin (p + 1)) : 𝕜 :=
  (-1 : 𝕜) ^ (k : ℕ) * (w (J k).1 : 𝕜) * ((Codifferential.frameDeriv U q (J k) : ℝ) : 𝕜)

private def wedgeVal (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n p) (q : Config ι n) (J : Idx ι n (p + 1)) : 𝕜 :=
  ∑ k, wedgeCoeff U w q J k * a.val q (J ∘ k.succAbove)

private theorem density_ext {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U)
    (w : ι → ℝ) (a : Smooth 𝕜 ι n p) (q : Config ι n) (J : Idx ι n (p + 1)) :
    (scale _ (density_smooth hU) a).ext w q J =
      density U q • (a.ext w q J - wedgeVal U w a q J) := by
  rw [scale_ext, smul_sub, sub_eq_add_neg]
  change _ + _ = Real.exp (-U (ambient q)) • a.ext w q J + _
  congr 1
  simp only [deriv_density hU, RCLike.real_smul_eq_coe_mul, wedgeVal, Finset.mul_sum,
    ← Finset.sum_neg_distrib, wedgeCoeff, density, Codifferential.frameDeriv,
    RCLike.ofReal_mul, RCLike.ofReal_neg]
  apply Finset.sum_congr rfl
  intro k _
  ring


private def wedgeMap (U : (ι → Amb n) → ℝ) (w : ι → ℝ) (q : Config ι n) :
    Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n (p + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => arr (fun J => ∑ k, wedgeCoeff U w q J k * component v (J ∘ k.succAbove))
      map_add' := fun v v' => by
        apply PiLp.ext
        intro J
        simp [component, arr, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply PiLp.ext
        intro J
        simp [component, arr, PiLp.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum] }

private theorem continuous_wedgeMap {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U)
    (w : ι → ℝ) : Continuous (fun q => (wedgeMap U w q : Arr 𝕜 ι n p →L[𝕜] _)) := by
  apply continuous_clm_apply.2
  intro v
  change Continuous (fun q => arr (fun J => ∑ k,
    wedgeCoeff U w q J k * component v (J ∘ k.succAbove)))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro J
  exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (RCLike.continuous_ofReal.comp
      (Codifferential.continuous_frameDeriv hU (J k)))).mul continuous_const)

private theorem wedgeMap_arr (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n p) (q : Config ι n) :
    wedgeMap U w q (arr (a.val q)) = arr (wedgeVal U w a q) := by
  have hS : (Real.sqrt p.factorial : 𝕜) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.2 (by positivity : (0 : ℝ) < p.factorial))
  have hr (I : Idx ι n p) : component (arr (a.val q)) I = a.val q I := by
    simp [component, arr, hS]
  change arr (fun J => ∑ k, wedgeCoeff U w q J k * component (arr (a.val q)) (J ∘ k.succAbove)) = _
  simp only [hr]
  rfl

private theorem density_ext_arr {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U)
    (w : ι → ℝ) (a : Smooth 𝕜 ι n p) (q : Config ι n) :
    arr ((scale _ (density_smooth hU) a).ext w q) =
      density U q • (arr (a.ext w q) - arr (wedgeVal U w a q)) := by
  apply PiLp.ext
  intro J
  simp only [arr, PiLp.toLp_apply, density_ext hU, PiLp.smul_apply,
    PiLp.sub_apply, RCLike.real_smul_eq_coe_mul]
  ring

private theorem wedge_fibre {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U)
    (w : ι → ℝ) (a : Smooth 𝕜 ι n p) (q : Config ι n) :
    arr (wedgeVal U w a q) ∈ fibre 𝕜 q (p + 1) := by
  let b := scale _ (density_smooth hU) a
  have hb : arr (b.ext w q) ∈ fibre 𝕜 q (p + 1) := by
    rw [← Smooth.val_d]
    exact (SmoothFormClass.proof 𝕜 ι n (p + 1) (b.d w) w).1 q
  have ha : arr (a.ext w q) ∈ fibre 𝕜 q (p + 1) := by
    rw [← Smooth.val_d]
    exact (SmoothFormClass.proof 𝕜 ι n (p + 1) (a.d w) w).1 q
  have hn : density U q ≠ 0 := Real.exp_ne_zero _
  have he : arr (a.ext w q) - arr (wedgeVal U w a q) =
      (density U q)⁻¹ • arr (b.ext w q) := by
    rw [density_ext_arr hU, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hs := (fibre 𝕜 q (p + 1)).smul_mem (((density U q)⁻¹ : ℝ) : 𝕜) hb
  have hd : arr (a.ext w q) - arr (wedgeVal U w a q) ∈ fibre 𝕜 q (p + 1) := by
    rw [he, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hs
  simpa only [sub_sub_cancel] using (fibre 𝕜 q (p + 1)).sub_mem ha hd

section Wedge

variable (ν : Measure (Config ι n)) [IsFiniteMeasure ν]

private def wedgeRaw {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U) (w : ι → ℝ) :
    Lp (Arr 𝕜 ι n p) 2 ν →L[𝕜] Lp (Arr 𝕜 ι n (p + 1)) 2 ν :=
  let C : C(Config ι n, Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n (p + 1)) :=
    ⟨wedgeMap U w, continuous_wedgeMap hU w⟩
  (ContinuousLinearMap.apply 𝕜 (Arr 𝕜 ι n (p + 1))).flip.holderL ν ⊤ 2 2
    (ContinuousMap.toLp ⊤ ν 𝕜 C)

private theorem wedgeRaw_ae {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U)
    (w : ι → ℝ) (v : Lp (Arr 𝕜 ι n p) 2 ν) :
    wedgeRaw ν hU w v =ᵐ[ν] fun q => wedgeMap U w q (v q) := by
  let C : C(Config ι n, Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 ι n (p + 1)) :=
    ⟨wedgeMap U w, continuous_wedgeMap hU w⟩
  filter_upwards [(ContinuousLinearMap.apply 𝕜 (Arr 𝕜 ι n (p + 1))).flip.coeFn_holder
    (r := 2) (ContinuousMap.toLp ⊤ ν 𝕜 C) v,
    ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := 𝕜) ν C] with q h₁ h₂
  exact h₁.trans (congrArg (fun L : Arr 𝕜 ι n p →L[𝕜] _ => L (v q)) h₂)

private def wedge {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U) (w : ι → ℝ) :
    FormSp 𝕜 ν p →L[𝕜] FormSp 𝕜 ν (p + 1) :=
  (formSpace 𝕜 ν (p + 1)).orthogonalProjectionOnto.comp
    ((wedgeRaw ν hU w).comp (formSpace 𝕜 ν p).subtypeL)

private theorem wedge_smooth {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U)
    (w : ι → ℝ) (a : Smooth 𝕜 ι n p) :
    IsClass (wedge ν hU w (cls ν a.val)) (wedgeVal U w a) := by
  let z := wedgeRaw ν hU w (cls ν a.val).val
  have hA := ((SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν).1
  have hz : z =ᵐ[ν] fun q => arr (wedgeVal U w a q) := by
    filter_upwards [wedgeRaw_ae ν hU w (cls ν a.val).val, hA] with q h₁ h₂
    exact h₁.trans ((congrArg (wedgeMap U w q) h₂).trans (wedgeMap_arr U w a q))
  have hm : z ∈ formSpace 𝕜 ν (p + 1) := by
    filter_upwards [hz] with q hq
    exact hq ▸ wedge_fibre hU w a q
  change IsClass ((formSpace 𝕜 ν (p + 1)).orthogonalProjectionOnto z) _
  rw [show z = (⟨z, hm⟩ : FormSp 𝕜 ν (p + 1)).val from rfl,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact hz

end Wedge

private theorem density_inner {U : (ι → Amb n) → ℝ} (hU : Continuous U)
    {μ ν : Measure (Config ι n)} (hν : ν = μ.withDensity fun q => ENNReal.ofReal (density U q))
    {x z : FormSp 𝕜 μ p} {y t : FormSp 𝕜 ν p}
    (ht : (t : Config ι n → Arr 𝕜 ι n p) =ᵐ[μ] x)
    (hz : (z : Config ι n → Arr 𝕜 ι n p) =ᵐ[μ] fun q =>
      density U q • (y : Config ι n → Arr 𝕜 ι n p) q) :
    ⟪x, z⟫_𝕜 = ⟪t, y⟫_𝕜 := by
  have hm : Measurable (fun q : Config ι n => ENNReal.ofReal (density U q)) :=
    (Real.continuous_exp.comp (hU.comp Codifferential.continuous_ambient).neg).measurable
      |>.ennreal_ofReal
  let F := fun q => ⟪t.val q, y.val q⟫_𝕜
  calc
    ⟪x, z⟫_𝕜 = ∫ q, density U q • F q ∂μ := by
      rw [show ⟪x, z⟫_𝕜 = ⟪x.val, z.val⟫_𝕜 from rfl, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, hz] with q h₁ h₂
      change ⟪x.val q, z.val q⟫_𝕜 = _
      rw [h₂]
      simp only [F, h₁, RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right, smul_eq_mul]
    _ = ∫ q, F q ∂μ.withDensity (fun q => ENNReal.ofReal (density U q)) := by
      rw [integral_withDensity_eq_integral_toReal_smul hm
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (.of_forall fun q => by
        change density U q • F q = (ENNReal.ofReal (density U q)).toReal • F q
        have hq : 0 ≤ density U q := (Real.exp_pos _).le
        rw [ENNReal.toReal_ofReal hq])
    _ = ⟪t, y⟫_𝕜 := (congrArg (fun m => ∫ q, F q ∂m) hν.symm).trans
      (L2.inner_def t.val y.val).symm

private theorem density_pair_val {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U)
    {μ ν : Measure (Config ι n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ν = μ.withDensity fun q => ENNReal.ofReal (density U q))
    {c d : ENNReal} (hc : c ≠ ⊤) (hle : ν ≤ c • μ) (hge : μ ≤ d • ν)
    (v : FormSp 𝕜 μ p) (a : Smooth 𝕜 ι n p) :
    ⟪v, cls μ (scale _ (density_smooth hU) a).val⟫_𝕜 =
      ⟪reclass hc hle v, cls ν a.val⟫_𝕜 := by
  have ha := (Measure.absolutelyContinuous_of_le_smul hge).ae_eq
    (((SmoothFormClass.proof 𝕜 ι n p a 0).2.2 ν).1)
  let b := scale _ (density_smooth hU) a
  have hb := ((SmoothFormClass.proof 𝕜 ι n p b 0).2.2 μ).1
  apply density_inner hU.continuous hν
    ((Measure.absolutelyContinuous_of_le_smul hge).ae_eq (reclass_ae hc hle v))
  filter_upwards [ha, hb] with q h₁ h₂
  rw [h₂, h₁]
  apply PiLp.ext
  intro I
  simp only [b, arr, PiLp.toLp_apply, scale_val, PiLp.smul_apply, density,
    RCLike.real_smul_eq_coe_mul]
  ring

private theorem density_pair_ext {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ smoothOrder U)
    {μ ν : Measure (Config ι n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ν = μ.withDensity fun q => ENNReal.ofReal (density U q))
    {c d : ENNReal} (hc : c ≠ ⊤) (hle : ν ≤ c • μ) (hge : μ ≤ d • ν)
    (w : ι → ℝ) (t : FormSp 𝕜 μ (p + 1)) (a : Smooth 𝕜 ι n p) :
    ⟪t, cls μ ((scale _ (density_smooth hU) a).ext w)⟫_𝕜 =
      ⟪reclass hc hle t, cls ν (a.ext w) - wedge ν hU w (cls ν a.val)⟫_𝕜 := by
  have ha := ((SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν).2.1
  let b := scale _ (density_smooth hU) a
  have hb := ((SmoothFormClass.proof 𝕜 ι n p b w).2.2 μ).2.1
  let y := cls ν (a.ext w) - wedge ν hU w (cls ν a.val)
  have hy : (y : Config ι n → Arr 𝕜 ι n (p + 1)) =ᵐ[ν] fun q =>
      arr (a.ext w q) - arr (wedgeVal U w a q) := by
    filter_upwards [Lp.coeFn_sub (cls ν (a.ext w)).val (wedge ν hU w (cls ν a.val)).val,
      ha, wedge_smooth ν hU w a] with q h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (· - ·) h₂ h₃)
  apply density_inner hU.continuous hν
    ((Measure.absolutelyContinuous_of_le_smul hge).ae_eq (reclass_ae hc hle t))
  filter_upwards [hb, (Measure.absolutelyContinuous_of_le_smul hge).ae_eq hy] with q h₁ h₂
  exact h₁.trans ((density_ext_arr hU w a q).trans (congrArg (density U q • ·) h₂.symm))

/-- Under a bounded positive change of density, the weak adjoint gains a bounded term. -/
theorem weighted_adjoint_change {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    {μ ν : Measure (Config ι n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ν = μ.withDensity fun q => ENNReal.ofReal (Real.exp (-U (ambient q))))
    {c d : ENNReal} (hc : c ≠ ⊤) (hle : ν ≤ c • μ) (hge : μ ≤ d • ν) (w : ι → ℝ) :
    ∃ B : FormSp 𝕜 ν (p + 1) →L[𝕜] FormSp 𝕜 ν p,
      ∀ (t : FormSp 𝕜 μ (p + 1)) (v : FormSp 𝕜 μ p),
        GraphAdjoint (extGraph 𝕜 μ w p) t v ↔
          GraphAdjoint (extGraph 𝕜 ν w p) (reclass hc hle t)
            (reclass hc hle v + B (reclass hc hle t)) := by
  let W := wedge (𝕜 := 𝕜) (p := p) ν hU w
  refine ⟨W.adjoint, fun t v => ?_⟩
  rw [graphAdjoint_smooth, graphAdjoint_smooth]
  have ht (a : Smooth 𝕜 ι n p) :
      (⟪v, cls μ (scale _ (density_smooth hU) a).val⟫_𝕜 =
        ⟪t, cls μ ((scale _ (density_smooth hU) a).ext w)⟫_𝕜) ↔
      (⟪reclass hc hle v + W.adjoint (reclass hc hle t), cls ν a.val⟫_𝕜 =
        ⟪reclass hc hle t, cls ν (a.ext w)⟫_𝕜) := by
    rw [density_pair_val hU hν hc hle hge, density_pair_ext hU hν hc hle hge,
      inner_add_left, W.adjoint_inner_left, inner_sub_right]
    exact eq_sub_iff_add_eq
  constructor
  · intro h a
    exact (ht a).mp (h _)
  · intro h a
    obtain ⟨b, rfl⟩ := scale_density_surj hU a
    exact (ht b).mpr (h b)

end
end SigmaModel.Bg.FormSmoothing
