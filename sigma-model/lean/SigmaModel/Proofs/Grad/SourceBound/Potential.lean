module

public import SigmaModel.Proofs.Grad.CompactLift.Potential
public import SigmaModel.Proofs.Stiff.Interpolation.Chart
public import SigmaModel.Proofs.Stiff.LocalMinimum.Cutoff
public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-!
# The moving-frame potential for GradSourceBound and GradResponseExists
P2:L3082–3093 and P2:L3146–3166. Split off the full quadratic before reading
the cutoff coordinates. The remainder has a smooth joint extension in the field,
linear frame, and cutoff coordinates.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad GradCompactLift Filter Set
open scoped Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
variable {V : Config g.Y (d+1)} {E : Frame d g.X}

structure Base (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) : Prop where
  dim : 2 ≤ d
  tau : 0 < D.tests.τ
  tau_lt : D.tests.τ < 1
  bump : IsBump D.φ
  frame : Stiff.IsFrame (D.pred V) E
  pred_pos : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0
  inside : ∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
    D.q V E z ∈ ambientChart (chart (D.tests.τ/2))
  energy : ContDiffOn ℝ ∞ (normalizedExtension D.incoming.U) (ambientChart (chart D.tests.τ))
  potential : ContDiff ℝ ∞ (D.W V E)

namespace Base

variable (h : Base D V E)

@[expose] def frameMap (x : g.X) : Amb d →L[ℝ] Amb (d+1) :=
  (Classical.choose (h.frame x).2.1).toContinuousLinearMap

theorem frameMap_apply (x : g.X) (u : Amb d) : h.frameMap x u = E x u :=
  (congrFun (Classical.choose_spec (h.frame x).2.1) u).symm

@[expose] def baseParam : Param g d := (fun Y => (V Y : Amb (d+1)), h.frameMap)

end Base

@[expose] def remainder (D : ConditionalData g d) (p : Param g d × (g.X → Amb d)) : ℝ :=
  coreA D p.1 p.2 + noiseP D p.1 p.2

@[expose] def quad (D : ConditionalData g d) (p : Param g d × EuclidCoords g.X d) : ℝ :=
  D.quad (fun x => p.1.2 x) (sites p.2)

theorem quad_smooth : ContDiff ℝ ∞ (quad D) := by
  unfold quad ConditionalData.quad sites
  refine ContDiff.div_const (ContDiff.sum fun x _ => ContDiff.sum fun y _ => ?_) _
  have hf (u : g.X) : ContDiff ℝ ∞
      (fun p : Param g d × EuclidCoords g.X d => p.1.2 u (euclidSite p.2 u)) :=
    ((contDiff_apply ℝ _ _).comp (contDiff_snd.comp contDiff_fst)).clm_apply
      ((ConditionalInterpolation.siteL u).contDiff.comp contDiff_snd)
  exact contDiff_const.mul ((hf x).inner ℝ (hf y))

namespace Base

variable (h : Base D V E)

include h in
theorem cuts_smooth : ContDiff ℝ ∞ (cuts D) :=
  contDiff_pi.mpr fun x =>
    (ConditionalLocalMinimum.cutCoord_smooth _ h.tau).comp
      (ConditionalInterpolation.siteL x).contDiff

include h in
private theorem cut_ne_one (z : EuclidCoords g.X d) (x : g.X) :
    ‖cuts D z x‖ < 1 :=
  (norm_cutCoord_le _ h.tau _).trans_lt (by linarith [h.tau_lt, h.tau])

theorem qc_smoothAt (z : EuclidCoords g.X d) (x : g.X) :
    ContDiffAt ℝ ∞ (fun p : Param g d × (g.X → Amb d) => qc D p.1 p.2 x)
      (h.baseParam, cuts D z) := by
  let p := (h.baseParam, cuts D z)
  have hn (Y : g.Y) : hat (p.1.1 Y) = (V Y : Amb (d+1)) :=
    hat_eq_self (norm_config V Y)
  have hV (Y : g.Y) : ContDiffAt ℝ ∞
      (fun s : Param g d × (g.X → Amb d) => hat (s.1.1 Y)) p :=
    contDiffAt_hat ((contDiff_apply ℝ _ Y).comp
      (contDiff_fst.comp contDiff_fst)).contDiffAt (ne_zero_of_norm_one (norm_config V Y))
  have hP : ContDiffAt ℝ ∞ (fun s : Param g d × (g.X → Amb d) =>
      predP D s.1.1 x) p := by
    unfold predP
    refine contDiffAt_hat (ContDiffAt.sum fun Y _ => (hV Y).const_smul _) ?_
    simpa only [hn, Grid.predict] using h.pred_pos x
  have hc : ContDiffAt ℝ ∞ (fun s : Param g d × (g.X → Amb d) => s.2 x) p :=
    ((contDiff_apply ℝ _ x).comp contDiff_snd).contDiffAt
  have hF : ContDiffAt ℝ ∞ (fun s : Param g d × (g.X → Amb d) => s.1.2 x) p :=
    ((contDiff_apply ℝ _ x).comp (contDiff_snd.comp contDiff_fst)).contDiffAt
  have hpos : 0 < 1 - ‖p.2 x‖ ^ 2 := by
    have := h.cut_ne_one z x
    exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) this two_ne_zero)
  exact (((contDiffAt_const.sub (hc.norm_sq ℝ)).sqrt hpos.ne').smul hP).add (hF.clm_apply hc)

theorem qc_base (z : EuclidCoords g.X d) : qc D h.baseParam (cuts D z) = D.q V E z := by
  funext x
  simp only [qc, baseParam, predP, hat_eq_self (norm_config V _), frameMap_apply]
  rfl

private theorem core_smoothAt (z : EuclidCoords g.X d) :
    ContDiffAt ℝ ∞ (fun p : Param g d × (g.X → Amb d) => coreA D p.1 p.2)
      (h.baseParam, cuts D z) := by
  let p := (h.baseParam, cuts D z)
  have hq : ContDiffAt ℝ ∞ (fun s : Param g d × (g.X → Amb d) => qc D s.1 s.2) p :=
    contDiffAt_pi.mpr (h.qc_smoothAt z)
  have hmem : qc D p.1 p.2 ∈ ambientChart (chart D.tests.τ) := by
    have he := (mem_ambientChart_chart _ _).mp ((h.qc_base z).symm ▸ (h.inside z).2)
    exact (mem_ambientChart_chart _ _).mpr ⟨he.1, fun e => (he.2 e).trans
      (by linarith [h.tau])⟩
  have hU := (h.energy.contDiffAt
    ((CompactMinimumComparison.ambientChart_open _).mem_nhds hmem)).comp p hq
  have hc (x : g.X) : ContDiffAt ℝ ∞ (fun s : Param g d × (g.X → Amb d) => s.2 x) p :=
    ((contDiff_apply ℝ _ x).comp contDiff_snd).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun s : Param g d × (g.X → Amb d) =>
      ∑ x, Real.log (1 - ‖s.2 x‖ ^ 2)) p := by
    refine ContDiffAt.sum fun x _ => (contDiffAt_const.sub ((hc x).norm_sq ℝ)).log ?_
    exact (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (h.cut_ne_one z x) two_ne_zero)).ne'
  have hF (x : g.X) : ContDiffAt ℝ ∞
      (fun s : Param g d × (g.X → Amb d) => s.1.2 x (s.2 x)) p :=
    (((contDiff_apply ℝ _ x).comp
      (contDiff_snd.comp contDiff_fst)).contDiffAt).clm_apply (hc x)
  have hQ : ContDiffAt ℝ ∞ (fun s : Param g d × (g.X → Amb d) =>
      D.quad (fun x => s.1.2 x) s.2) p := by
    unfold ConditionalData.quad
    refine ContDiffAt.div_const (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ => ?_) _
    exact contDiffAt_const.mul ((hF x).inner ℝ (hF y))
  exact (hU.add (hlog.div_const _)).sub hQ

end Base

theorem potential_eq {v : g.Y → Amb (d+1)} (hv : ∀ Y, v Y ≠ 0)
    (F : g.X → Amb d →L[ℝ] Amb (d+1)) (z : EuclidCoords g.X d)
    (hq : ∀ x, qc D (v,F) (cuts D z) x ≠ 0) :
    normalizedExtension (fun V' => D.W V' (fun x => F x) z) v =
      remainder D ((v,F), cuts D z) + quad D ((v,F), z) := by
  have he : D.q (fun Y => unitSpin (v Y) (hv Y)) (fun x => F x) z =
      qc D (v,F) (cuts D z) := rfl
  rw [normalizedExtension_of _ hv, ConditionalData.W]
  dsimp only
  rw [he, normalizedExtension_of _ hq]
  unfold remainder coreA noiseP quad
  rw [normalizedExtension_of _ hq]
  simp only [Grid.Wzero, Grid.noiseChord, Grid.mean]
  simp only [unitSpin]
  rw [show (fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)) = cuts D z from rfl,
    show euclidSite z = sites z from rfl]
  simp only [cuts, sites]
  ring

namespace Base

variable (h : Base D V E)

private theorem noise_eq_sub (z : EuclidCoords g.X d) :
    noiseP D h.baseParam (cuts D z) =
      D.W V E z - coreA D h.baseParam (cuts D z) - quad D (h.baseParam, z) := by
  have hv (Y : g.Y) : (V Y : Amb (d+1)) ≠ 0 := ne_zero_of_norm_one (norm_config V Y)
  have hq (x : g.X) : qc D h.baseParam (cuts D z) x ≠ 0 := by
    rw [h.qc_base]
    exact ne_zero_of_norm_one ((h.inside z).1 x)
  have he := potential_eq (D := D) hv h.frameMap z hq
  have hf : (fun x => ⇑(h.frameMap x)) = E := funext fun x => funext (h.frameMap_apply x)
  rw [hf, normalizedExtension_config] at he
  change D.W V E z = remainder D (h.baseParam, cuts D z) + quad D (h.baseParam, z) at he
  unfold remainder at he
  linarith only [he]

private theorem noise_cont : Continuous (fun z => noiseP D h.baseParam (cuts D z)) := by
  have hc : Continuous (fun z => coreA D h.baseParam (cuts D z)) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hcut : Continuous (fun z : EuclidCoords g.X d => (h.baseParam, cuts D z)) :=
      continuous_const.prodMk h.cuts_smooth.continuous
    exact ContinuousAt.comp (g := fun y : Param g d × (g.X → Amb d) => coreA D y.1 y.2)
      (f := fun z : EuclidCoords g.X d => (h.baseParam, cuts D z))
      (h.core_smoothAt z).continuousAt hcut.continuousAt
  have hq : Continuous (fun z => quad D (h.baseParam, z)) :=
    (quad_smooth (D := D)).continuous.comp (continuous_const.prodMk continuous_id)
  rw [funext h.noise_eq_sub]
  exact (h.potential.continuous.sub hc).sub hq

private theorem mean_ne (z : EuclidCoords g.X d) {Y : g.Y} {x : g.X}
    (hx : g.Q D.φ Y x ≠ 0) :
    ∑ y, g.Q D.φ Y y • hat (qc D h.baseParam (cuts D z) y) ≠ 0 := by
  have hn := h.noise_cont
  have he (s : EuclidCoords g.X d) (y : g.X) :
      hat (qc D h.baseParam (cuts D s) y) = D.q V E s y := by
    rw [h.qc_base, hat_eq_self ((h.inside s).1 y)]
  have heq (z : EuclidCoords g.X d) : noiseP D h.baseParam (cuts D z) =
      ∑ y, ‖(V y : Amb (d+1)) - hat (∑ x, g.Q D.φ y x • D.q V E z x)‖ ^ 2 / 2 := by
    simp only [noiseP, he]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show hat (h.baseParam.1 y) = (V y : Amb (d+1)) from hat_eq_self (norm_config V y)]
  rw [funext heq] at hn
  have hdis (Y Y' : g.Y) (y : g.X) (hY : g.Q D.φ Y y ≠ 0) (hY' : g.Q D.φ Y' y ≠ 0) :
      Y = Y' := by
    have hs : g.index y = Y := by
      by_contra hh
      exact hY (CompactMinimumComparison.Q_support g D.φ Y y hh)
    have hs' : g.index y = Y' := by
      by_contra hh
      exact hY' (CompactMinimumComparison.Q_support g D.φ Y' y hh)
    exact hs.symm.trans hs'
  simp only [he]
  exact blockMean_ne_zero h.dim D.trunc h.tau h.tau_lt (g.Q D.φ)
    (CompactMinimumComparison.Q_nonneg h.bump g) hdis (D.pred V) E h.frame
    (fun Y => (V Y : Amb (d+1))) (norm_config V) hn z Y x hx

/-- The compact-coordinate part of the regular potential is smooth in all its arguments. -/
theorem remainder_smoothAt (z : EuclidCoords g.X d) :
    ContDiffAt ℝ ∞ (remainder D) (h.baseParam, cuts D z) := by
  let p := (h.baseParam, cuts D z)
  refine (h.core_smoothAt z).add ?_
  unfold noiseP
  refine ContDiffAt.sum fun Y _ => ContDiffAt.div_const (ContDiffAt.norm_sq ℝ ?_) _
  have hv : ContDiffAt ℝ ∞ (fun s : Param g d × (g.X → Amb d) => hat (s.1.1 Y)) p :=
    contDiffAt_hat ((contDiff_apply ℝ _ Y).comp
      (contDiff_fst.comp contDiff_fst)).contDiffAt (ne_zero_of_norm_one (norm_config V Y))
  refine hv.sub ?_
  by_cases hall : ∀ x, g.Q D.φ Y x = 0
  · simpa only [hall, zero_smul, Finset.sum_const_zero, show hat (0 : Amb (d+1)) = 0 by
      simp [hat]] using
        (contDiffAt_const (x := p) (c := (0 : Amb (d+1))) : ContDiffAt ℝ ∞ _ p)
  · obtain ⟨x, hx⟩ := not_forall.mp hall
    refine contDiffAt_hat (ContDiffAt.sum fun y _ => ContDiffAt.const_smul _ ?_)
      (h.mean_ne z hx)
    refine contDiffAt_hat (h.qc_smoothAt z y) ?_
    rw [h.qc_base]
    exact ne_zero_of_norm_one ((h.inside z).1 y)

/-- Derivative of the remainder for a prescribed first jet of the parameters. -/
@[expose] def dotRem (v : Param g d) (z : EuclidCoords g.X d) : ℝ :=
  fderiv ℝ (remainder D) (h.baseParam, cuts D z) (v, 0)

theorem dotRem_smooth (v : Param g d) : ContDiff ℝ ∞ (h.dotRem v) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  have h' := (h.remainder_smoothAt z).fderiv_right (m := ∞) (by simp)
  have hc : ContDiffAt ℝ ∞ (fun z : EuclidCoords g.X d => (h.baseParam, cuts D z)) z :=
    (contDiff_const.prodMk h.cuts_smooth).contDiffAt
  exact (h'.comp z hc).clm_apply contDiffAt_const

theorem dotRem_saturated (v : Param g d) (z z' : EuclidCoords g.X d)
    (hz : ∀ x, euclidSite z x = euclidSite z' x ∨
      (D.tests.τ / 16 < ‖euclidSite z x‖ ∧ D.tests.τ / 16 < ‖euclidSite z' x‖)) :
    h.dotRem v z = h.dotRem v z' := by
  suffices cuts D z = cuts D z' by unfold dotRem; rw [this]
  funext x
  rcases hz x with hx | ⟨hx, hy⟩
  · exact congrArg (cutCoord D.trunc D.tests.τ) hx
  · unfold cuts cutCoord
    rw [D.trunc.zero _ ((le_div_iff₀ h.tau).mpr (by linarith)),
      D.trunc.zero _ ((le_div_iff₀ h.tau).mpr (by linarith)), zero_smul, zero_smul]

theorem dotRem_jets (v : Param g d) : ConditionalInterpolation.PolyJets (h.dotRem v) :=
  ConditionalInterpolation.polyJets_of_bounded (h.dotRem_smooth v)
    (ConditionalInterpolation.bounded_jets_of_saturated (by have := h.dim; omega)
      (h.dotRem_smooth v) (div_nonneg h.tau.le (by norm_num)) (h.dotRem_saturated v))

end Base

/-- The derivative of the uncut quadratic with respect to its frame. -/
@[expose] def dotQuad (F F' : g.X → Amb d →L[ℝ] Amb (d+1)) (z : EuclidCoords g.X d) : ℝ :=
  (∑ x, ∑ y, g.A D.φ D.incoming.K x y *
    (inner ℝ (F' x (euclidSite z x)) (F y (euclidSite z y)) +
      inner ℝ (F x (euclidSite z x)) (F' y (euclidSite z y)))) / 2

theorem hasDerivAt_quad (F F' : g.X → Amb d →L[ℝ] Amb (d+1)) (z : EuclidCoords g.X d) :
    HasDerivAt (fun t : ℝ => D.quad (fun x => (F x + t • F' x : Amb d →L[ℝ] Amb (d+1)))
      (euclidSite z)) (dotQuad (D := D) F F' z) 0 := by
  unfold ConditionalData.quad dotQuad
  refine HasDerivAt.div_const (HasDerivAt.fun_sum fun x _ =>
    HasDerivAt.fun_sum fun y _ => HasDerivAt.const_mul _ ?_) _
  have h (x : g.X) : HasDerivAt (fun t : ℝ => (F x + t • F' x) (euclidSite z x))
      (F' x (euclidSite z x)) 0 := by
    simpa only [add_apply, smul_apply, id, one_smul]
      using ((hasDerivAt_id (0 : ℝ)).smul_const (F' x (euclidSite z x))).const_add
        (F x (euclidSite z x))
  simpa only [add_apply, smul_apply, zero_smul, add_zero, zero_add, add_comm]
    using HasDerivAt.inner ℝ (h x) (h y)

theorem dotQuad_jets (F F' : g.X → Amb d →L[ℝ] Amb (d+1)) :
    ConditionalInterpolation.PolyJets (dotQuad (D := D) F F') := by
  open ConditionalInterpolation in
  have hl (A : g.X → Amb d →L[ℝ] Amb (d+1)) (x : g.X) :
      PolyJets (fun z : EuclidCoords g.X d => A x (euclidSite z x)) :=
    polyJets_clm ((A x).comp (siteL x))
  open ConditionalInterpolation in
  have hi (A B : g.X → Amb d →L[ℝ] Amb (d+1)) (x y : g.X) :
      PolyJets (fun z : EuclidCoords g.X d =>
        inner ℝ (A x (euclidSite z x)) (B y (euclidSite z y))) :=
    polyJets_bilinear (innerSL ℝ) (hl A x) (hl B y)
  open ConditionalInterpolation in
  unfold dotQuad
  simp_rw [div_eq_inv_mul]
  exact polyJets_const_mul (polyJets_sum Finset.univ fun x _ =>
      polyJets_sum Finset.univ fun y _ =>
        polyJets_const_mul (polyJets_add (hi F' F x y) (hi F F' x y))
          (g.A D.φ D.incoming.K x y)) (2 : ℝ)⁻¹

namespace Base

variable (h : Base D V E)

theorem hasDerivAt_variation (v : Variation g d) (z : EuclidCoords g.X d) :
    HasDerivAt (fun t => normalizedExtension
      (fun V' => D.W V' (v.frames E t) z) (v.field V t))
      (h.dotRem (v.w, v.frameDot) z + dotQuad (D := D) h.frameMap v.frameDot z) 0 := by
  let u (t : ℝ) := h.baseParam + t • (v.w, v.frameDot)
  have hu : HasDerivAt u (v.w, v.frameDot) 0 := by
    simpa only [u, id, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (v.w, v.frameDot)).const_add h.baseParam
  have hu0 : u 0 = h.baseParam := by
    apply Prod.ext
    · funext Y
      change (V Y : Amb (d+1)) + (0 : ℝ) • v.w Y = V Y
      simp
    · funext x
      change h.frameMap x + (0 : ℝ) • v.frameDot x = h.frameMap x
      apply ContinuousLinearMap.ext
      intro a
      simp only [add_apply, smul_apply, zero_smul, add_zero]
  have hb : HasDerivAt (fun t => remainder D (u t, cuts D z))
      (h.dotRem (v.w, v.frameDot) z) 0 := by
    have ht := hu.prodMk (hasDerivAt_const (0 : ℝ) (cuts D z))
    have hh := (h.remainder_smoothAt z).differentiableAt (by simp)
    rw [← hu0] at hh
    have he := hh.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ht
    simpa only [dotRem, hu0, Function.comp_def] using he
  have hh := hb.add (hasDerivAt_quad (D := D) h.frameMap v.frameDot z)
  refine hh.congr_of_eventuallyEq ?_
  have hcoarse : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ Y, (u t).1 Y ≠ 0 := by
    rw [eventually_all]
    intro Y
    have hc : ContinuousAt (fun t => (u t).1 Y) 0 :=
      (continuous_apply Y).continuousAt.comp (continuous_fst.continuousAt.comp hu.continuousAt)
    exact hc.eventually_ne (by rw [hu0]; exact ne_zero_of_norm_one (norm_config V Y))
  have hfine : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, qc D (u t) (cuts D z) x ≠ 0 := by
    rw [eventually_all]
    intro x
    have hs := (h.qc_smoothAt z x).continuousAt
    rw [← hu0] at hs
    have hc := ContinuousAt.comp
      (g := fun p : Param g d × (g.X → Amb d) => qc D p.1 p.2 x)
      (f := fun t : ℝ => (u t, cuts D z)) hs (hu.continuousAt.prodMk continuousAt_const)
    refine hc.eventually_ne ?_
    rw [Function.comp_apply, hu0, h.qc_base]
    exact ne_zero_of_norm_one ((h.inside z).1 x)
  filter_upwards [hcoarse, hfine] with t hcoarse hfine
  have he : v.frames E t = fun x => ((u t).2 x : Amb d → Amb (d+1)) := by
    funext x a
    change E x a + t • v.frameDot x a = (h.frameMap x + t • v.frameDot x) a
    rw [add_apply, smul_apply, h.frameMap_apply]
  rw [he]
  exact potential_eq (v := (u t).1) hcoarse (u t).2 z hfine

theorem variation_eq (v : Variation g d) :
    D.variationW V E none v = fun z =>
      h.dotRem (v.w, v.frameDot) z + dotQuad (D := D) h.frameMap v.frameDot z :=
  funext fun z => (h.hasDerivAt_variation v z).deriv

include h in
theorem variation_jets (v : Variation g d) :
    Bg.HasPolynomialJets (D.variationW V E none v) := by
  rw [h.variation_eq v]
  exact ConditionalInterpolation.polyJets_add (h.dotRem_jets (v.w, v.frameDot))
    (dotQuad_jets h.frameMap v.frameDot)

end Base

end

end SigmaModel.GradSourceBound







