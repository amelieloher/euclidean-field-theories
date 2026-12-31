module

public import SigmaModel.Proofs.Grad.SourceBound.Potential

/-!
# GradSourceBound, the shortest frame
P2:L3148–3151. The joint extension in the shortest frame agrees near the base
point with the function whose jets are bounded by the local Taylor estimate.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad GradCompactLift Filter
open scoped Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
variable {V : Config g.Y (d+1)} {E : Frame d g.X}

variable (h : Base D V E)

@[expose] def shortFrame (v : g.Y → Amb (d+1)) (x : g.X) : Amb d →L[ℝ] Amb (d+1) :=
  let T := D.pred V x
  let T' := predP D v x
  h.frameMap x - ((1 + inner ℝ T T')⁻¹ •
    (innerSL ℝ T').comp (h.frameMap x)).smulRight (T + T')

theorem predP_base (x : g.X) : predP D h.baseParam.1 x = D.pred V x := by
  simp only [predP, Base.baseParam, hat_eq_self (norm_config V _)]
  rfl

theorem shortFrame_apply (v : g.Y → Amb (d+1)) (x : g.X) (u : Amb d) :
    shortFrame h v x u = transport (D.pred V x) (predP D v x) (E x u) := by
  simp only [shortFrame, transport, sub_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    div_eq_inv_mul, h.frameMap_apply, smul_eq_mul]

theorem shortFrame_base (x : g.X) : shortFrame h h.baseParam.1 x = h.frameMap x := by
  ext u
  rw [shortFrame_apply, predP_base, h.frameMap_apply, transport, (h.frame x).2.2 u]
  simp

theorem predP_smoothAt (x : g.X) :
    ContDiffAt ℝ ∞ (fun v => predP D v x) h.baseParam.1 := by
  unfold predP
  have hh (Y : g.Y) : ContDiffAt ℝ ∞ (fun v : g.Y → Amb (d+1) => hat (v Y)) h.baseParam.1 :=
    contDiffAt_hat (contDiff_apply ℝ _ Y).contDiffAt (ne_zero_of_norm_one (norm_config V Y))
  refine contDiffAt_hat (ContDiffAt.sum fun Y _ => (hh Y).const_smul _) ?_
  simpa only [Base.baseParam, hat_eq_self (norm_config V _), Grid.predict] using h.pred_pos x

theorem shortFrame_smoothAt (x : g.X) :
    ContDiffAt ℝ ∞ (fun v => shortFrame h v x) h.baseParam.1 := by
  have hp := predP_smoothAt h x
  have hi : ContDiffAt ℝ ∞ (fun v => (1 + inner ℝ (D.pred V x) (predP D v x))⁻¹)
      h.baseParam.1 := by
    refine (contDiffAt_const.add (contDiffAt_const.inner ℝ hp)).inv ?_
    rw [predP_base, real_inner_self_eq_norm_sq, (h.frame x).1]
    norm_num
  have hf : ContDiffAt ℝ ∞ (fun v => (innerSL ℝ (predP D v x)).comp (h.frameMap x))
      h.baseParam.1 :=
    ((innerSL ℝ).contDiff.contDiffAt.comp _ hp).clm_comp contDiffAt_const
  exact contDiffAt_const.sub ((hi.smul hf).smulRight (contDiffAt_const.add hp))

theorem shortFrame_deriv (v : g.Y → Amb (d+1)) (x : g.X) (u : Amb d) :
    fderiv ℝ (fun v => shortFrame h v x) h.baseParam.1 v u =
      -inner ℝ (fderiv ℝ (fun s => predP D s x) h.baseParam.1 v) (E x u) • D.pred V x := by
  let T := D.pred V x
  let e := E x u
  let t (s : ℝ) := predP D (h.baseParam.1 + s • v) x
  let U := fderiv ℝ (fun s => predP D s x) h.baseParam.1 v
  have hT : ‖T‖ = 1 := (h.frame x).1
  have h0 : t 0 = T := by simp only [t, zero_smul, add_zero, predP_base, T]
  have hv : HasDerivAt (fun s : ℝ => h.baseParam.1 + s • v) v 0 := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add h.baseParam.1
  have ht : HasDerivAt t U 0 := by
    have hp := (predP_smoothAt h x).differentiableAt (by simp)
    rw [show h.baseParam.1 = h.baseParam.1 + (0 : ℝ) • v by simp] at hp
    simpa only [zero_smul, add_zero, Function.comp_def] using
      hp.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  have hh0 : inner ℝ T e = 0 := (h.frame x).2.2 u
  have hi := HasDerivAt.inner ℝ ht (hasDerivAt_const (0 : ℝ) e)
  have hj := (HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) T) ht).const_add 1
  have hn : 1 + inner ℝ T (t 0) ≠ 0 := by
    rw [h0, real_inner_self_eq_norm_sq, hT]
    norm_num
  have hquot := hi.div hj hn
  have hk := (hquot.smul (ht.const_add T)).const_sub e
  have hder : HasDerivAt (fun s => transport T (t s) e) (-inner ℝ U e • T) 0 := by
    refine hk.congr_deriv ?_
    simp only [Pi.div_apply, h0, hh0, real_inner_self_eq_norm_sq, hT,
      inner_zero_left, inner_zero_right, zero_add, add_zero, one_pow, zero_mul, zero_div,
      zero_smul, sub_zero, show T + T = (2 : ℝ) • T from (two_smul ℝ T).symm, smul_smul,
      neg_smul]
    congr 1
    ring_nf
  have hf := (shortFrame_smoothAt h x).differentiableAt (by simp)
  rw [show h.baseParam.1 = h.baseParam.1 + (0 : ℝ) • v by simp] at hf
  have hg := hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  have he := (ContinuousLinearMap.apply ℝ (Amb (d+1)) u).hasFDerivAt.comp_hasDerivAt 0 hg
  have h2 : HasDerivAt (fun s => transport T (t s) e)
      (fderiv ℝ (fun s => shortFrame h s x) h.baseParam.1 v u) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, shortFrame_apply,
      add_zero, zero_smul, t, T, e] using he
  exact h2.unique hder

@[expose] def shortParam (v : g.Y → Amb (d+1)) : Param g d :=
  (v, shortFrame h v)

theorem shortParam_smoothAt : ContDiffAt ℝ ∞ (shortParam h) h.baseParam.1 :=
  contDiffAt_id.prodMk (contDiffAt_pi.mpr (shortFrame_smoothAt h))

theorem shortParam_base : shortParam h h.baseParam.1 = h.baseParam :=
  Prod.ext rfl (funext (shortFrame_base h))

@[expose] def shortRem (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d) :=
  normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1

theorem shortRem_eventually (z : EuclidCoords g.X d) :
    shortRem D V E =ᶠ[𝓝 (h.baseParam.1, z)]
      fun p => remainder D (shortParam h p.1, cuts D p.2) := by
  let p₀ := (h.baseParam.1,z)
  have hV : ∀ᶠ p in 𝓝 p₀, ∀ Y, p.1 Y ≠ 0 := by
    rw [eventually_all]
    intro Y
    exact ((continuous_apply Y).comp continuous_fst).continuousAt.eventually_ne
      (ne_zero_of_norm_one (norm_config V Y))
  let f (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d) := (shortParam h p.1, cuts D p.2)
  have hf : ContinuousAt f p₀ := by
    have h1 : ContinuousAt
        (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => shortParam h p.1) p₀ :=
      ContinuousAt.comp (g := shortParam h)
        (f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => p.1)
        (shortParam_smoothAt h).continuousAt continuous_fst.continuousAt
    exact h1.prodMk (h.cuts_smooth.continuous.comp continuous_snd).continuousAt
  have hf0 : f p₀ = (h.baseParam, cuts D z) := by
    dsimp only [f,p₀]
    rw [shortParam_base]
  have hq : ∀ᶠ p in 𝓝 p₀, ∀ x, qc D (shortParam h p.1) (cuts D p.2) x ≠ 0 := by
    rw [eventually_all]
    intro x
    have he : ContinuousAt (fun p : Param g d × (g.X → Amb d) => qc D p.1 p.2 x) (f p₀) := by
      rw [hf0]
      exact (h.qc_smoothAt z x).continuousAt
    refine (he.comp (f := f) hf).eventually_ne ?_
    change qc D (f p₀).1 (f p₀).2 x ≠ 0
    rw [hf0, h.qc_base]
    exact ne_zero_of_norm_one ((h.inside z).1 x)
  filter_upwards [hV,hq] with p hp hqp
  let V' : Config g.Y (d+1) := fun Y => unitSpin (p.1 Y) (hp Y)
  have hF : D.localFrame V E V' = fun x u => shortFrame h p.1 x u := by
    funext x u
    rw [shortFrame_apply]
    rfl
  have hh := potential_eq (D := D) hp (shortFrame h p.1) p.2 hqp
  rw [normalizedExtension_of _ hp] at hh
  change D.W V' (fun x => shortFrame h p.1 x) p.2 = _ at hh
  unfold shortRem
  rw [normalizedExtension_of _ hp]
  change D.W V' (D.localFrame V E V') p.2 -
    D.quad (D.localFrame V E V') (euclidSite p.2) = _
  rw [hF, hh]
  change _ + quad D (shortParam h p.1,p.2) - quad D (shortParam h p.1,p.2) = _
  exact add_sub_cancel_right _ _

theorem shortRem_smoothAt (z : EuclidCoords g.X d) :
    ContDiffAt ℝ ∞ (shortRem D V E) (h.baseParam.1,z) := by
  have hh := h.remainder_smoothAt z
  rw [← shortParam_base h] at hh
  let f : (g.Y → Amb (d+1)) × EuclidCoords g.X d → Param g d × (g.X → Amb d) :=
    fun p => (shortParam h p.1, cuts D p.2)
  have hf : ContDiffAt ℝ ∞ f (h.baseParam.1,z) := by
    have hs : ContDiffAt ℝ ∞ (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        shortParam h p.1) (h.baseParam.1,z) :=
      (shortParam_smoothAt h).comp
        (f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => p.1)
        (h.baseParam.1,z) contDiffAt_fst
    exact hs.prodMk (h.cuts_smooth.comp contDiff_snd).contDiffAt
  exact (hh.comp (f := f) (h.baseParam.1,z) hf).congr_of_eventuallyEq
    (shortRem_eventually h z)


theorem shortRem_base (z : EuclidCoords g.X d) :
    shortRem D V E (h.baseParam.1,z) = remainder D (h.baseParam,cuts D z) := by
  have he := (shortRem_eventually h z).eq_of_nhds
  simpa only [shortParam_base] using he

theorem shortRem_coarse (z : EuclidCoords g.X d) (u : g.Y → Amb (d+1)) :
    fderiv ℝ (shortRem D V E) (h.baseParam.1,z) (u,0) =
      h.dotRem (fderiv ℝ (shortParam h) h.baseParam.1 u) z := by
  rw [(shortRem_eventually h z).fderiv_eq]
  let f : (g.Y → Amb (d+1)) × EuclidCoords g.X d → Param g d × (g.X → Amb d) :=
    fun p => (shortParam h p.1, cuts D p.2)
  let p := (h.baseParam.1,z)
  have hdf : HasFDerivAt f
      (((fderiv ℝ (shortParam h) h.baseParam.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((fderiv ℝ (cuts D) z).comp (ContinuousLinearMap.snd ℝ _ _))) p := by
    have h1 := ((shortParam_smoothAt h).differentiableAt (by simp)).hasFDerivAt
    have h2 := (h.cuts_smooth.differentiable (by simp) z).hasFDerivAt
    exact (h1.comp p (hasFDerivAt_fst (p := p))).prodMk
      (h2.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have hfp : f p = (h.baseParam,cuts D z) := by dsimp only [f,p]; rw [shortParam_base]
  have hf := (h.remainder_smoothAt z).differentiableAt (by simp)
  rw [← hfp] at hf
  change fderiv ℝ (remainder D ∘ f) p (u,0) = _
  rw [(hf.hasFDerivAt.comp p hdf).fderiv]
  rw [hfp]
  change fderiv ℝ (remainder D) (h.baseParam,cuts D z)
    (fderiv ℝ (shortParam h) h.baseParam.1 u, fderiv ℝ (cuts D) z 0) = _
  rw [map_zero]
  rfl

end

end SigmaModel.GradSourceBound


