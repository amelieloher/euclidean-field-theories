module

public import SigmaModel.Statements.Grad.ResponseParts
public import SigmaModel.Proofs.Grad.ResponseVelocity.Defect
public import SigmaModel.Proofs.Grad.ResponseVelocity.Law
public import SigmaModel.Proofs.Grad.FrameRule.FrameRule
public import SigmaModel.Proofs.Grad.VelocityExpansion.Chart
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# GradResponseVelocity (P2:L3203–3207; L3093 and L3178–3182 of the pinned file)
The velocity of the lift is tangent and close to the mean generator. It is
`v - M q = (F - M) q + Dq u`, where `F - M` is a spin generator of size `l·t` (`Defect.lean`), and
`Dq` is bounded uniformly in the cutoff, so that the norm of the response gives the second part.

The norm of the response (`GradResponseNorm`, P2:L3190–3192) is a hypothesis.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped NNReal ENNReal

namespace SigmaModel.GradResponseVelocity

variable {g : Grid} {d : ℕ}

/-- One site of the lifted velocity: measurability, tangency and the pointwise bound of its
distance to the mean generator, given a bounded differential of the spin chart. -/
private theorem site_facts (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (w : g.Y → Amb (d+1)) (u : EuclidCoords g.X d → EuclidCoords g.X d) (hu : Measurable u)
    (x : g.X) {K δ : ℝ} (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) (he : E x = e)
    (hpred : ‖D.pred V x‖ = 1) (hq : ∀ z, ‖D.q V E z x‖ = 1)
    (hc : ContDiff ℝ 1 (fun y => spinAt (D.pred V x) e (cutCoord D.trunc D.tests.τ y)))
    (hK : ∀ y a, ‖fderiv ℝ (fun y => spinAt (D.pred V x) e (cutCoord D.trunc D.tests.τ y)) y a‖
      ≤ K * ‖a‖)
    (hskew : Bg.SpinSkew (frameVelocity D V w x))
    (hδ : ‖dotT D V w x - meanGenerator D V w x (D.pred V x)‖ ≤ δ) :
    Measurable (fun z => liftVelocity D V E w u z x) ∧
    (∀ z, inner ℝ (D.q V E z x) (liftVelocity D V E w u z x) = 0) ∧
    (∀ z, ‖liftVelocity D V E w u z x‖ ≤ ‖frameVelocity D V w x‖ + K * ‖euclidSite (u z) x‖) ∧
    ∀ z, ‖liftVelocity D V E w u z x - meanGenerator D V w x (D.q V E z x)‖ ≤
      2 * δ + K * ‖euclidSite (u z) x‖ := by
  set h := fun y : Amb d => spinAt (D.pred V x) e (cutCoord D.trunc D.tests.τ y) with hh
  let π : EuclidCoords g.X d →L[ℝ] Amb d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x, a))
  have hπ (z : EuclidCoords g.X d) : π z = euclidSite z x := rfl
  have hqx : (fun z => D.q V E z x) = h ∘ π := by
    funext z
    change spinAt (D.pred V x) (E x) (cutCoord D.trunc D.tests.τ (euclidSite z x)) = _
    rw [he]
    rfl
  have hqz (z : EuclidCoords g.X d) : D.q V E z x = h (π z) := congrFun hqx z
  have hd : Differentiable ℝ h := hc.differentiable one_ne_zero
  have hfd (z a : EuclidCoords g.X d) :
      fderiv ℝ (fun z' => D.q V E z' x) z a = fderiv ℝ h (π z) (π a) := by
    rw [hqx, fderiv_comp z (hd _) π.differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  have hv (z : EuclidCoords g.X d) : liftVelocity D V E w u z x =
      frameVelocity D V w x (h (π z)) + fderiv ℝ h (π z) (π (u z)) := by
    rw [← hqz, ← hfd]
    rfl
  have hDq (z : EuclidCoords g.X d) :
      ‖fderiv ℝ h (π z) (π (u z))‖ ≤ K * ‖euclidSite (u z) x‖ := hK _ _
  have hunit (z : EuclidCoords g.X d) : ‖h (π z)‖ = 1 := hqz z ▸ hq z
  refine ⟨?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have hcont : Continuous (fun p : Amb d × Amb d => fderiv ℝ h p.1 p.2) :=
      ((hc.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
    have hm1 : Measurable (fun z => frameVelocity D V w x (h (π z))) :=
      ((frameVelocity D V w x).continuous.comp (hc.continuous.comp π.continuous)).measurable
    have hm2 : Measurable (fun z => fderiv ℝ h (π z) (π (u z))) :=
      hcont.measurable.comp (π.continuous.measurable.prodMk (π.continuous.measurable.comp hu))
    exact (funext hv : (fun z => liftVelocity D V E w u z x) = _) ▸ hm1.add hm2
  · have h1 : inner ℝ (h (π z)) (frameVelocity D V w x (h (π z))) = 0 := by
      have h0 := hskew (h (π z)) (h (π z))
      rw [real_inner_comm] at h0
      linarith
    have h2 : inner ℝ (h (π z)) (fderiv ℝ h (π z) (π (u z))) = 0 := by
      have hsur (y : Amb d) : ‖h y‖ = 1 := by
        have := hunit (fun i => y i.2)
        exact this
      have h3 := (hd (π z)).hasFDerivAt.norm_sq
      have h4 : HasFDerivAt (fun y => ‖h y‖ ^ 2) (0 : Amb d →L[ℝ] ℝ) (π z) := by
        simp only [hsur, one_pow]
        exact hasFDerivAt_const _ _
      have h5 := DFunLike.congr_fun (h3.unique h4) (π (u z))
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        _root_.zero_apply] at h5
      exact (smul_eq_zero.mp h5).resolve_left two_ne_zero
    rw [hqz, hv, inner_add_right, h1, h2, add_zero]
  · rw [hv]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hDq z))
    refine ((frameVelocity D V w x).le_opNorm _).trans_eq ?_
    rw [hunit, mul_one]
  · have hsplit : liftVelocity D V E w u z x - meanGenerator D V w x (D.q V E z x) =
        Bg.spinGenerator (D.pred V x) (dotT D V w x - meanGenerator D V w x (D.pred V x))
          (h (π z)) + fderiv ℝ h (π z) (π (u z)) := by
      rw [hv, hqz, frameVelocity, _root_.add_apply]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hDq z))
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hunit, mul_one]
    refine (LocFreeMoment.spinGenerator_norm _ _).trans ?_
    rw [hpred, mul_one]
    exact mul_le_mul_of_nonneg_left hδ zero_le_two

/-- A variable which is bounded by a constant plus a multiple of an `Lp` variable is in `Lp`,
for a law of mass at most one. -/
private theorem lp_of_le {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {r : ℝ≥0}
    (hr : (1 : ℝ≥0∞) ≤ r) {f : Ω → E} {U : Ω → F} (hf : AEStronglyMeasurable f μ)
    (hU : MemLp U (r : ℝ≥0∞) μ) {A K N : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hN : euclidLp μ r U ≤ N) (hb : ∀ z, ‖f z‖ ≤ A + K * ‖U z‖) :
    MemLp f (r : ℝ≥0∞) μ ∧ euclidLp μ r f ≤ A + K * N := by
  have hG : MemLp (fun z => A + K * ‖U z‖) (r : ℝ≥0∞) μ :=
    (memLp_const A).add (hU.norm.const_mul K)
  have hfm : MemLp f (r : ℝ≥0∞) μ := hG.mono' hf (ae_of_all _ hb)
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg.trans hN
  refine ⟨hfm, ENNReal.toReal_le_of_le_ofReal (by positivity) ?_⟩
  have h1 : eLpNorm (fun _ : Ω => A) (r : ℝ≥0∞) μ ≤ ENNReal.ofReal A := by
    refine (eLpNorm_le_of_ae_bound (C := A) aestronglyMeasurable_const
      (ae_of_all _ fun _ => (Real.norm_of_nonneg hA).le)).trans ?_
    refine mul_le_of_le_one_left' ?_
    exact ENNReal.rpow_le_one prob_le_one (by positivity)
  have h2 : eLpNorm (fun z => K * ‖U z‖) (r : ℝ≥0∞) μ ≤ ENNReal.ofReal (K * N) := by
    have h3 : eLpNorm U (r : ℝ≥0∞) μ ≤ ENNReal.ofReal N := by
      rw [← ENNReal.ofReal_toReal hU.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hN
    have h4 : eLpNorm (fun z => K * ‖U z‖) (r : ℝ≥0∞) μ =
        ‖K‖ₑ * eLpNorm U (r : ℝ≥0∞) μ := by
      rw [← eLpNorm_norm U hU.aestronglyMeasurable]
      exact eLpNorm_const_smul K (fun z => ‖U z‖) (r : ℝ≥0∞) μ
    rw [h4, Real.enorm_of_nonneg hK, ENNReal.ofReal_mul hK]
    exact mul_le_mul_right h3 _
  calc eLpNorm f (r : ℝ≥0∞) μ
      ≤ eLpNorm (fun z => A + K * ‖U z‖) (r : ℝ≥0∞) μ := eLpNorm_mono_real hf hb
    _ ≤ eLpNorm (fun _ : Ω => A) (r : ℝ≥0∞) μ +
        eLpNorm (fun z => K * ‖U z‖) (r : ℝ≥0∞) μ := eLpNorm_add_le hr
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal (K * N) := add_le_add h1 h2
    _ = ENNReal.ofReal (A + K * N) := (ENNReal.ofReal_add hA (mul_nonneg hK hN0)).symm

end SigmaModel.GradResponseVelocity

namespace SigmaModel

open GradResponseVelocity in
/-- The velocity is tangent and close to the mean generator, given the norm of the response.
P2:L3203–3207. -/
theorem GradResponseVelocity.proof_of (hNorm : GradResponseNorm.Stmt) :
    GradResponseVelocity.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨α₁, τ₁, hα₁, hτ₁, hN⟩ := hNorm d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨K, hK, hchart⟩ := GradVelocityExpansion.chart_derivative_bounds (d := d) trunc
  obtain ⟨S, hS, hsum⟩ := CompactLocalCentres.exp_siteDist_sum (a := a/2) (by positivity)
  obtain ⟨_, _, hfr⟩ := GradFrameRule.proof a B ha hB
  have hS0 : 0 ≤ S := le_trans (by norm_num) hS
  refine ⟨min α₁ (a/8), min τ₁ 1, by positivity, by positivity, fun α hα hαα r hr => ?_⟩
  obtain ⟨Cn, hCn, hN⟩ := hN α hα (hαα.trans (min_le_left _ _)) r hr
  set Cg := 2 * (B * (α⁻¹)^2 * (1 + B * S) * S) with hCg
  have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
  refine ⟨2 * Cg + K * Cn, by positivity, fun τ hτ hττ => ?_⟩
  have hτ1 : τ ≤ 1 := hττ.trans (min_le_right _ _)
  obtain ⟨b₀, hb₀, hN⟩ := hN τ hτ (hττ.trans (min_le_left _ _))
  refine ⟨b₀, hb₀, fun g D hgL hDτ hDt hb V hV E hI w hw u hu hres => ?_⟩
  intro v x
  have hR := hN g D hgL hDτ hDt hb V hV E hI w hw u hu hres x
  obtain ⟨hg, -, -, -, hprec, -, -, -, hq, -, hE, hpred, -, -⟩ := hI
  have hb0 : 0 ≤ D.b := by linarith
  obtain ⟨-, hf⟩ := hfr (a/2) (by positivity) (by linarith) g d D hg hprec.2.2.2.2.2 V hpred
    E hE w hw
  have hδ := dot_sub_mean_le D V w hw hα
    (show 8 * α ≤ a by linarith [hαα.trans (min_le_right _ _)]) hB.le hS0 (hsum g.coarse)
    hprec.2.2.2.2.1 hprec.2.2.2.2.2 hpred x
  obtain ⟨e, he⟩ := (hE x).2.1
  have hτD : 0 < D.tests.τ := by rw [hDτ]; exact hτ
  obtain ⟨hcd, hbd⟩ := hchart D.tests.τ hτD (hDτ ▸ hτ1) (D.pred V x) (hE x).1 e
  rw [← hDt] at hcd hbd
  obtain ⟨hm, htan, hbv, hbr⟩ := site_facts D V E w u hu x e he (hE x).1
    (fun z => (hq z).1 x) hcd (fun y a => (hbd y a).1) (hf x).1 hδ
  have := isZeroOrProbabilityMeasure_euclidLaw D.b (D.W V E)
  have hr1 : (1 : ℝ≥0∞) ≤ r := by exact_mod_cast le_trans one_le_two hr
  set l := localScale D α V x with hl
  set t := edgeAverage α (generator V w) (g.index x) with ht
  set e₀ := edgeAverage α (Bg.ambientConfig V) (g.index x) with he₀
  have ht0 : 0 ≤ t := GradCoordinateMoments.edgeAverage_nonneg _ _ _
  have he0 : 0 ≤ e₀ := GradCoordinateMoments.edgeAverage_nonneg _ _ _
  have hel : e₀ ≤ l := le_add_of_nonneg_left (Real.rpow_nonneg hb0 _)
  have hδ0 : 0 ≤ Cg * e₀ * t := by positivity
  refine ⟨hm, ?_, ae_of_all _ htan, ?_⟩
  · exact (lp_of_le hr1 hm.aestronglyMeasurable hR.1 (norm_nonneg _) hK.le hR.2 hbv).1
  have hqm : Measurable (fun z => D.q V E z x) := by
    have hc : Continuous (fun z : EuclidCoords g.X d => euclidSite z x) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
        (continuous_pi fun i => continuous_apply (x, i))
    refine ((hcd.continuous.comp hc).congr fun z => ?_).measurable
    change spinAt (D.pred V x) e (cutCoord D.trunc D.tests.τ (euclidSite z x)) =
      spinAt (D.pred V x) (E x) (cutCoord D.trunc D.tests.τ (euclidSite z x))
    rw [he]
  have hmm : Measurable (fun z => v z x - meanGenerator D V w x (D.q V E z x)) :=
    hm.sub ((meanGenerator D V w x).continuous.measurable.comp hqm)
  refine (lp_of_le hr1 hmm.aestronglyMeasurable hR.1 (mul_nonneg zero_le_two hδ0) hK.le hR.2
    hbr).2.trans ?_
  have h1 : Cg * e₀ * t ≤ Cg * l * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hel hCg0) ht0
  calc 2 * (Cg * e₀ * t) + K * (Cn * l * t) ≤ 2 * (Cg * l * t) + K * (Cn * l * t) := by linarith
    _ = (2 * Cg + K * Cn) * l * t := by ring

end SigmaModel
