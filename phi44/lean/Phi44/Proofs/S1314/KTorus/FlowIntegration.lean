module

public import Phi44.Proofs.S1314.TorusRev.DriverLaw
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S1314.KTorus.GibbsStein
import Phi44.Proofs.S1314.KTorus.CorrelationDerivative
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.Variational
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.PathContinuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Initial-spin integration by parts on the product of the Gibbs and driver laws. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace Phi44.Proofs.KTorus

open TorusRev TorusRev.Infra

variable {L : ℕ} [NeZero L]

private abbrev eucl : TorusField L ≃L[ℝ] TorusE L := (PiLp.continuousLinearEquiv 2 ℝ _).symm

/-- The pathwise flow at time `t` with the variance-two additive driver. -/
noncomputable def torusFlowE (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0)
    (a : TorusE L) (w : Wiener.WienerPath (TorusSite L)) : TorusE L :=
  gradientDiffusionPath (torusPot L m g) (contDiff_torusPot m g)
    (-m) (torusPot_hess m g hg) a (Real.sqrt 2 • w) t

/-- A spin at nonnegative time, as a function of its initial field and unscaled driver. -/
noncomputable def flowSpin (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) (x : TorusSite L)
    (a : TorusField L) (w : Wiener.WienerPath (TorusSite L)) : ℝ :=
  torusFlowE m g hg t (WithLp.toLp 2 a) w x

private theorem continuous_flowSpin (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) (x : TorusSite L) :
    Continuous (Function.uncurry (flowSpin m g hg t x)) := by
  have hc := continuous_gradientDiffusionPath_eval (torusPot L m g) (contDiff_torusPot m g)
    (-m) (torusPot_hess m g hg) t
  exact (PiLp.continuous_apply 2 (fun _ : TorusSite L => ℝ) x).comp
    (hc.comp (((PiLp.continuous_toLp 2 _).comp continuous_fst).prodMk
      (continuous_const_smul (Real.sqrt 2) |>.comp continuous_snd)))

private theorem differentiable_flowSpin (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) (x : TorusSite L)
    (w : Wiener.WienerPath (TorusSite L)) :
    Differentiable ℝ (fun a => flowSpin m g hg t x a w) := by
  intro a
  obtain ⟨A, _, _, hA⟩ := conditionalDerivativeFlow_path_variational (torusPot L m g)
    (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) (eucl a) (Real.sqrt 2 • w) (T := t) t.2
  have hd := hA t (right_mem_Icc.mpr t.2)
  rw [Real.toNNReal_coe] at hd
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : TorusSite L => ℝ) x).differentiableAt.comp a
    (hd.differentiableAt.comp a (eucl (L := L)).differentiableAt))

theorem sitePartial_flowSpin (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) (i x : TorusSite L)
    (a : TorusField L) (w : Wiener.WienerPath (TorusSite L)) :
    sitePartial i (fun b => flowSpin m g hg t x b w) a =
      fderiv ℝ (fun b => torusFlowE m g hg t b w) (WithLp.toLp 2 a) (PiLp.single 2 i 1) x := by
  let T := PiLp.proj (𝕜 := ℝ) 2 (fun _ : TorusSite L => ℝ) x
  obtain ⟨A, _, _, hA⟩ := conditionalDerivativeFlow_path_variational (torusPot L m g)
    (contDiff_torusPot m g) (-m) (torusPot_hess m g hg) (eucl a) (Real.sqrt 2 • w) (T := t) t.2
  have hd := hA t (right_mem_Icc.mpr t.2)
  rw [Real.toNNReal_coe] at hd
  change HasFDerivAt (fun b => torusFlowE m g hg t b w) (A t) (eucl a) at hd
  have h := (T.hasFDerivAt.comp (eucl a) hd).comp a (eucl (L := L)).hasFDerivAt
  have he := congrArg (fun D : TorusField L →L[ℝ] ℝ => D (Pi.single i 1)) h.fderiv
  change sitePartial i (fun b => flowSpin m g hg t x b w) a = (A t (PiLp.single 2 i 1)) x at he
  rw [he, ← hd.fderiv]
  rfl

private theorem measurable_partial_flowSpin (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) (i x : TorusSite L) :
    Measurable (fun z : TorusField L × Wiener.WienerPath (TorusSite L) =>
      sitePartial i (fun a => flowSpin m g hg t x a z.2) z.1) := by
  let F (w : Wiener.WienerPath (TorusSite L)) (a : TorusE L) := torusFlowE m g hg t a w
  have h := continuous_gradientDiffusionPath_eval (torusPot L m g) (contDiff_torusPot m g)
    (-m) (torusPot_hess m g hg) t
  have hc : Continuous (Function.uncurry F) := h.comp (continuous_snd.prodMk
    ((continuous_const_smul (Real.sqrt 2)).comp continuous_fst))
  have hm := measurable_fderiv_apply_const_with_param ℝ hc (PiLp.single 2 i 1)
  have he : Measurable (fun z : TorusField L × Wiener.WienerPath (TorusSite L) =>
      ((z.2, WithLp.toLp 2 z.1) : Wiener.WienerPath (TorusSite L) × TorusE L)) :=
    measurable_snd.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp measurable_fst)
  have hD := ((PiLp.continuous_apply 2 (fun _ : TorusSite L => ℝ) x).measurable.comp hm).comp he
  convert hD using 1
  funext z
  exact sitePartial_flowSpin m g hg t i x z.1 z.2

private theorem abs_partial_flowSpin_le (m g : ℝ) (hg : 0 ≤ g) (t : ℝ≥0) (i x : TorusSite L)
    (z : TorusField L × Wiener.WienerPath (TorusSite L)) :
    ‖sitePartial i (fun a => flowSpin m g hg t x a z.2) z.1‖ ≤ Real.exp (-m * (t : ℝ)) := by
  let X (a : TorusE L) := torusFlowE m g hg t a z.2
  let v : TorusE L := PiLp.single 2 i 1
  have hv : ‖v‖ = 1 := by
    change ‖(PiLp.single 2 i 1 : TorusE L)‖ = 1
    rw [PiLp.norm_single, norm_one]
  rw [sitePartial_flowSpin]
  have hLip : LipschitzWith ⟨Real.exp (-m * (t : ℝ)), (Real.exp_pos _).le⟩ X := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact gradientDiffusionPath_sub_le (torusPot L m g) (contDiff_torusPot m g)
      (-m) (torusPot_hess m g hg) a b (Real.sqrt 2 • z.2) t
  exact (PiLp.norm_apply_le (p := 2) _ x).trans
    (((ContinuousLinearMap.le_opNorm _ v).trans_eq (by rw [hv, mul_one])).trans
      (norm_fderiv_le_of_lipschitz ℝ hLip))

private theorem hasLaw_initial_driver {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m g : ℝ} {μ : Measure (TorusField L)}
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g μ ξ φ P) :
    HasLaw (fun ω => (φ 0 ω, driverPath m g φ ω))
      (μ.prod (Wiener.wienerMeasure (TorusSite L))) P := by
  have hA := hsol.initial_law.aemeasurable
  have hW := aemeasurable_driverPath hsol
  have hi : IndepFun (φ 0) (driverPath m g φ) P :=
    (indepFun_driverPath hsol).comp (PiLp.continuous_ofLp 2 _).measurable measurable_id
  exact ⟨hA.prodMk hW, by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hA hW).1 hi, hsol.initial_law.map_eq,
      map_driverPath hsol]⟩

/-- After averaging the derivative with the independent additive driver, the
Gibbs score transfers the initial derivative to multiplication by minus the
initial drift. -/
theorem integral_flowSpin_partial_eq_score
    (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (t : ℝ≥0) (i x : TorusSite L) :
    (∫ ω, sitePartial i (fun a => flowSpin m g hg.le t x a (driverPath m g φ ω)) (φ 0 ω) ∂P) =
      ∫ ω, -torusLangevinDrift L m g (φ 0 ω) i * φ t ω x ∂P := by
  let μ := torusGibbs L m g
  let ν := Wiener.wienerMeasure (TorusSite L)
  let Z (ω : Ω) := (φ 0 ω, driverPath m g φ ω)
  let F := Function.uncurry (flowSpin m g hg.le t x)
  let G (z : TorusField L × Wiener.WienerPath (TorusSite L)) :=
    sitePartial i (fun a => flowSpin m g hg.le t x a z.2) z.1
  let S (z : TorusField L × Wiener.WienerPath (TorusSite L)) :=
    -torusLangevinDrift L m g z.1 i * F z
  have hd := Bridge.torus_density (L := L) m g hg
  have : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hZ : HasLaw Z (μ.prod ν) P := hasLaw_initial_driver hsol
  have hFx : F ∘ Z =ᵐ[P] fun ω => φ t ω x := by
    filter_upwards [hsol.continuous] with ω hw
    exact congrArg (fun a : TorusE L => a x) (toLp_eq_gradientDiffusionPath (m := m) hg.le hw t).symm
  have hFmeas : Measurable F := (continuous_flowSpin m g hg.le t x).measurable
  have hFm : MemLp F 2 (μ.prod ν) := by
    have hin : MemLp (fun ω => φ t ω x) 2 P := by
      have hx : MemLp (fun a : TorusField L => a x) 2 μ := by
        simpa only [pow_one] using S12Exist.torusPower_memLp m g hg hd x 1
      exact ((hstation L m g hg Ω P ξ φ hsol).1 t t.2).memLp_comp hx
    rw [← hZ.map_eq, memLp_map_measure_iff hFmeas.aestronglyMeasurable hZ.aemeasurable]
    exact hin.ae_eq hFx.symm
  have hGmeas : Measurable G := measurable_partial_flowSpin m g hg.le t i x
  have hG : Integrable G (μ.prod ν) :=
    (integrable_const (Real.exp (-m * (t : ℝ)))).mono' hGmeas.aestronglyMeasurable
      (ae_of_all _ (abs_partial_flowSpin_le m g hg.le t i x))
  have hSm : MemLp (fun z : TorusField L × Wiener.WienerPath (TorusSite L) =>
      -torusLangevinDrift L m g z.1 i) 2 (μ.prod ν) := by
    have h := S12Exist.score_memLp m g hg hd i
    rw [show sitePartial i (gibbsEnergy L m g) =
      (fun a => -torusLangevinDrift L m g a i) from funext (sitePartial_gibbsEnergy_eq_neg_drift m g i)] at h
    exact h.comp_measurePreserving measurePreserving_fst
  have hS : Integrable S (μ.prod ν) := (hSm.integrable_mul hFm).congr
    (ae_of_all _ fun z => Pi.mul_apply ..)
  have hp : (∫ z, G z ∂μ.prod ν) = ∫ z, S z ∂μ.prod ν := by
    rw [integral_prod_symm G hG, integral_prod_symm S hS]
    apply integral_congr_ae
    have hF₁ := hFm.integrable (by norm_num)
    filter_upwards [hF₁.prod_left_ae, hG.prod_left_ae, hS.prod_left_ae] with w hwF hwG hwS
    exact integral_sitePartial_gibbs m g i hd (differentiable_flowSpin m g hg.le t x w) hwF hwG hwS
  have hs : S ∘ Z =ᵐ[P] fun ω => -torusLangevinDrift L m g (φ 0 ω) i * φ t ω x := by
    filter_upwards [hFx] with ω hw
    exact congrArg (fun a => -torusLangevinDrift L m g (φ 0 ω) i * a) hw
  change (∫ ω, (G ∘ Z) ω ∂P) = _
  rw [← integral_congr_ae hs, hZ.integral_comp hG.aestronglyMeasurable,
    hZ.integral_comp hS.aestronglyMeasurable, hp]

theorem torus_pairing_reverse
    (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {t : ℝ} (ht : 0 ≤ t) (f h : TorusField L → ℝ) (hf : Measurable f) (hh : Measurable h) :
    (∫ ω, f (φ t ω) * h (φ 0 ω) ∂P) = ∫ ω, f (φ 0 ω) * h (φ t ω) ∂P := by
  let s (j : Fin 2) : ℝ := if j = 0 then 0 else t
  have hs (j : Fin 2) : s j ∈ Icc 0 t := by
    by_cases hj : j = 0 <;> simp only [s, hj, ite_true, ite_false, mem_Icc, le_refl, ht, and_self]
  obtain ⟨hl, hr⟩ := hstation L m g hg Ω P ξ φ hsol
  have hmap := hr t ht 2 s hs
  have hm₁ : AEMeasurable (fun ω j => φ (t - s j) ω) P :=
    AEMeasurable.of_eval fun j => (hl _ (sub_nonneg.mpr (hs j).2)).aemeasurable
  have hm₂ : AEMeasurable (fun ω j => φ (s j) ω) P :=
    AEMeasurable.of_eval fun j => (hl _ (hs j).1).aemeasurable
  let A (p : Fin 2 → TorusField L) := f (p 0) * h (p 1)
  have hA : Measurable A := (hf.comp (measurable_pi_apply 0)).mul (hh.comp (measurable_pi_apply 1))
  have he := congrArg (fun μ => ∫ p, A p ∂μ) hmap
  rw [integral_map hm₁ hA.aestronglyMeasurable, integral_map hm₂ hA.aestronglyMeasurable] at he
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simpa only [A, s, ite_true, ite_false, h10, sub_zero, sub_self] using he

/-- The kernel is the expectation of the derivative in the initial spin at
the origin, as in paper line 4535. -/
theorem torusDynKernel_eq_integral_flowSpin_partial
    (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (t : ℝ≥0) (x : TorusSite L) :
    torusDynKernel φ P t x =
      ∫ ω, sitePartial 0 (fun a => flowSpin m g hg.le t x a (driverPath m g φ ω)) (φ 0 ω) ∂P := by
  have he (r : ℝ) (hr : 0 ≤ r) :
      torusDynCorrelation φ P r x = ∫ ω, φ 0 ω x * φ r ω 0 ∂P := by
    have h := torus_pairing_reverse hstation hg hsol hr
      (fun z => z 0) (fun z => z x) (measurable_pi_apply _) (measurable_pi_apply _)
    simpa only [torusDynCorrelation, mul_comm] using h.symm
  have hd := (torusSpinPair_hasDerivWithinAt hstation hg hsol t t.2 x 0).congr
    (fun r hr => he r hr) (he t t.2)
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t := uniqueDiffOn_Ici 0 t t.2
  rw [torusDynKernel, hd.derivWithin hu, integral_flowSpin_partial_eq_score hstation hg hsol,
    ← integral_neg]
  have hc : Continuous (fun z : TorusField L => torusLangevinDrift L m g z 0) :=
    (continuous_apply 0).comp (continuous_torusLangevinDrift m g)
  have h := torus_pairing_reverse hstation hg hsol t.2
    (fun z => -torusLangevinDrift L m g z 0) (fun z => z x)
    hc.neg.measurable (measurable_pi_apply x)
  calc
    _ = ∫ ω, -torusLangevinDrift L m g (φ t ω) 0 * φ 0 ω x ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = _ := h

end Phi44.Proofs.KTorus
