module

public import Phi44.Proofs.S1314.KTorus.FlowIntegration
public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.S1314.KTorus.Linearisation
import Phi44.Proofs.S1314.KTorus.WalkComparison
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.Variational
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.PathContinuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The derivative in the initial spin obeys the walk equation of paper line 4474. -/

public section

open MeasureTheory Set Filter InnerProductSpace
open scoped Matrix NNReal Gradient

namespace Phi44.Proofs.KTorus

open TorusRev TorusRev.Infra

variable {L : ℕ} [NeZero L]

private abbrev walkFieldEquiv : TorusE L ≃L[ℝ] TorusField L :=
  PiLp.continuousLinearEquiv 2 ℝ _

private theorem walkNegHess_apply (m g : ℝ) (φ v : TorusE L) (x : TorusSite L) :
    (-(HelfferSjostrand.hess (torusPot L m g) φ) v) x =
      (laplacian L *ᵥ WithLp.ofLp v) x - (m + 3 * g * φ x ^ 2) * v x := by
  let d : TorusField L → TorusField L := fun ψ => torusLangevinDrift L m g ψ
  have hd' : ContDiff ℝ 1 d := by
    refine contDiff_pi.2 fun i => ?_
    simp only [d, torusLangevinDrift, laplacian_mulVec_apply]
    fun_prop
  have hd := hd'.differentiable one_ne_zero (walkFieldEquiv φ)
  have h := (walkFieldEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp φ
    (hd.hasFDerivAt.comp φ walkFieldEquiv.toContinuousLinearMap.hasFDerivAt)).fderiv
  have he : (fun a : TorusE L => -∇ (torusPot L m g) a) = walkFieldEquiv.symm ∘ d ∘ walkFieldEquiv := by
    rw [gradient_torusPot]
    funext a
    change -(WithLp.toLp 2 fun i => -d (WithLp.ofLp a) i) =
      WithLp.toLp 2 (d (WithLp.ofLp a))
    ext i
    change -(-d (WithLp.ofLp a) i) = d (WithLp.ofLp a) i
    exact neg_neg _
  change fderiv ℝ (walkFieldEquiv.symm ∘ d ∘ walkFieldEquiv) φ = _ at h
  rw [← he, fderiv_fun_neg] at h
  change -(HelfferSjostrand.hess (torusPot L m g) φ) = _ at h
  have hv := congrArg (fun A : TorusE L →L[ℝ] TorusE L => (A v).ofLp x) h
  rw [← fderiv_torusLangevinDrift_apply m g (WithLp.ofLp φ) (WithLp.ofLp v) x]
  exact hv

private noncomputable def walkVariation (m g : ℝ) (hg : 0 ≤ g)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) (t : ℝ) : TorusE L :=
  fderiv ℝ (fun b => torusFlowE m g hg t.toNNReal b w) a (PiLp.single 2 0 1)

private theorem torusWalkSolution_walkVariation (m g : ℝ) (hg : 0 ≤ g)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) :
    IsTorusWalkSolution L
      (fun t x => m + 3 * g * torusFlowE m g hg t.toNNReal a w x ^ 2)
      (fun t => WithLp.ofLp (walkVariation m g hg a w t)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA, _, hf⟩ := conditionalDerivativeFlow_path_variational (torusPot L m g)
      (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) a (Real.sqrt 2 • w) (T := 0) le_rfl
    simp only [walkVariation, torusFlowE, (hf 0 (by simp)).fderiv, hA, ContinuousLinearMap.id_apply,
      PiLp.ofLp_single]
  · intro x t ht
    obtain ⟨A, _, hA, hf⟩ := conditionalDerivativeFlow_path_variational (torusPot L m g)
      (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) a (Real.sqrt 2 • w)
      (T := t + 1) (by linarith)
    have htI : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    let v : TorusE L := PiLp.single 2 0 1
    have hd := (hA t htI).clm_apply (hasDerivWithinAt_const t (Icc 0 (t + 1)) v)
    simp only [map_zero, add_zero] at hd
    rw [← (hf t htI).fderiv] at hd
    have hj : HasDerivWithinAt (walkVariation m g hg a w)
        (-(HelfferSjostrand.hess (torusPot L m g) (torusFlowE m g hg t.toNNReal a w))
          (walkVariation m g hg a w t)) (Ici 0) t := by
      refine hd.congr_of_mem ?_ htI |>.mono_of_mem_nhdsWithin ?_
      · intro s hs
        exact congrArg (fun D : TorusE L →L[ℝ] TorusE L => D v) (hf s hs).fderiv
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (Iic_mem_nhds (show t < t + 1 by linarith)))
    have hh := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : TorusSite L => ℝ) x).hasFDerivAt.comp_hasDerivWithinAt t hj
    change HasDerivWithinAt (fun s => (walkVariation m g hg a w s) x)
      ((-(HelfferSjostrand.hess (torusPot L m g) (torusFlowE m g hg t.toNNReal a w)))
        (walkVariation m g hg a w t) x) (Ici 0) t at hh
    simpa only [neg_apply, walkNegHess_apply] using hh

private theorem fixedTime_walkVariation_measurable (m g : ℝ) (hg : 0 ≤ g) (t : ℝ) :
    Measurable (fun z : Wiener.WienerPath (TorusSite L) × TorusE L =>
      walkVariation m g hg z.2 z.1 t) := by
  let F (w : Wiener.WienerPath (TorusSite L)) (a : TorusE L) := torusFlowE m g hg t.toNNReal a w
  have h := continuous_gradientDiffusionPath_eval (torusPot L m g) (contDiff_torusPot m g)
    (-m) (torusPot_hess m g hg) t.toNNReal
  have hc : Continuous (Function.uncurry F) := h.comp (continuous_snd.prodMk
    ((continuous_const_smul (Real.sqrt 2)).comp continuous_fst))
  exact measurable_fderiv_apply_const_with_param ℝ hc (PiLp.single 2 0 1)

/-- The first variation exists pathwise, and its mean is the kernel. The time
zero value, positivity and Poisson estimate follow from the walk equation. -/
theorem torusKernel_eq_mean_walkSolution (hwalk : WalkBounds.Stmt)
    (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P) :
    (∃ υ : ℝ → Ω → TorusField L,
      (∀ᵐ ω ∂P, IsTorusWalkSolution L (fun t x => m + 3 * g * φ t ω x ^ 2) (fun t => υ t ω)) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : TorusSite L,
        Integrable (fun ω => υ t ω x) P ∧ torusDynKernel φ P t x = ∫ ω, υ t ω x ∂P) ∧
    (∀ x : TorusSite L, torusDynKernel φ P 0 x = if x = 0 then 1 else 0) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : TorusSite L,
      0 ≤ torusDynKernel φ P t x ∧
      torusDynKernel φ P t x ≤ Real.exp (|m| * t) * poissonTail (8 * t) (torusDistInf x 0) := by
  let a (ω : Ω) : TorusE L := WithLp.toLp 2 (φ 0 ω)
  let w := driverPath m g φ
  let υ (t : ℝ) (ω : Ω) := WithLp.ofLp (walkVariation m g hg.le (a ω) (w ω) t)
  have hsolWalk : ∀ᵐ ω ∂P, IsTorusWalkSolution L
      (fun t x => m + 3 * g * φ t ω x ^ 2) (fun t => υ t ω) := by
    filter_upwards [hsol.continuous] with ω hw
    have hp := torusWalkSolution_walkVariation m g hg.le (a ω) (w ω)
    refine ⟨hp.1, fun x t ht => ?_⟩
    have he := toLp_eq_gradientDiffusionPath (m := m) hg.le hw t.toNNReal
    rw [Real.coe_toNNReal _ ht] at he
    have h := hp.2 x t ht
    change HasDerivWithinAt (fun s => υ s ω x)
      ((laplacian L *ᵥ υ t ω) x - (m + 3 * g * (torusFlowE m g hg.le t.toNNReal (a ω) (w ω) x) ^ 2) *
        υ t ω x) (Ici 0) t at h
    rw [show torusFlowE m g hg.le t.toNNReal (a ω) (w ω) x = φ t ω x from
      congrArg (fun e : TorusE L => e x) he.symm] at h
    exact h
  have hpathBounds : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∀ x, 0 ≤ υ t ω x ∧
      υ t ω x ≤ Real.exp (|m| * t) * poissonTail (8 * t) (torusDistInf x 0) := by
    filter_upwards [hsol.continuous, hsolWalk] with ω hω hυ
    let V (t : ℝ) (x : TorusSite L) := m + 3 * g * φ t ω x ^ 2
    have hm (t : ℝ) (x : TorusSite L) : m ≤ V t x :=
      le_add_of_nonneg_right (by positivity)
    let W (t : ℝ) := V (max t 0)
    have hW (x : TorusSite L) : Continuous fun t => W t x :=
      (continuousOn_const.add (continuousOn_const.mul ((hω x).pow 2))).comp_continuous
        (continuous_id.max continuous_const) fun t => le_max_right t 0
    have hw : IsTorusWalkSolution L W (fun t => υ t ω) := by
      refine ⟨hυ.1, fun x t ht => ?_⟩
      simpa only [W, max_eq_left ht, V] using hυ.2 x t ht
    have hp (t : ℝ) (ht : 0 ≤ t) (x : TorusSite L) : 0 ≤ υ t ω x :=
      ((hwalk.2.1 L m W (fun s => υ s ω) hW (fun t => hm (max t 0)) hw t ht).1 x)
    exact fun t ht x => ⟨hp t ht x, torusWalk_le_poissonTail hυ (fun s _ => hm s) hp ht x⟩
  have hEq (t : ℝ) (ht : 0 ≤ t) (x : TorusSite L) :
      torusDynKernel φ P t x = ∫ ω, υ t ω x ∂P := by
    have hk := torusDynKernel_eq_integral_flowSpin_partial hstation hg hsol t.toNNReal x
    rw [Real.coe_toNNReal _ ht] at hk
    simpa only [υ, walkVariation, sitePartial_flowSpin, a, w] using hk
  have hInt (t : ℝ) (ht : 0 ≤ t) (x : TorusSite L) : Integrable (fun ω => υ t ω x) P := by
    have ha : AEMeasurable a P := (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      hsol.initial_law.aemeasurable
    have hm := (fixedTime_walkVariation_measurable m g hg.le t).comp_aemeasurable
      ((aemeasurable_driverPath hsol).prodMk ha)
    have hx := (PiLp.continuous_apply 2 (fun _ : TorusSite L => ℝ) x).measurable.comp_aemeasurable hm
    refine (integrable_const (Real.exp (|m| * t) * poissonTail (8 * t) (torusDistInf x 0))).mono'
      hx.aestronglyMeasurable ?_
    filter_upwards [hpathBounds] with ω hω
    exact (Real.norm_of_nonneg (hω t ht x).1).trans_le (hω t ht x).2
  refine ⟨⟨υ, hsolWalk, fun t ht x => ⟨hInt t ht x, hEq t ht x⟩⟩, ?_, ?_⟩
  · intro x
    rw [hEq 0 le_rfl]
    have hzero : (fun ω => υ 0 ω x) =ᵐ[P] fun _ => if x = 0 then 1 else 0 := by
      filter_upwards [hsolWalk] with ω hω
      rw [show υ 0 ω = Pi.single 0 1 from hω.1, Pi.single_apply]
    rw [integral_congr_ae hzero, integral_const, probReal_univ, one_smul]
  · intro t ht x
    rw [hEq t ht]
    constructor
    · exact integral_nonneg_of_ae (hpathBounds.mono fun _ hw => (hw t ht x).1)
    · have h := integral_mono_ae (hInt t ht x)
        (integrable_const (Real.exp (|m| * t) * poissonTail (8 * t) (torusDistInf x 0)))
        (hpathBounds.mono fun _ hw => (hw t ht x).2)
      simpa only [integral_const, probReal_univ, one_smul] using h

end Phi44.Proofs.KTorus
