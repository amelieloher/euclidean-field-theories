module

public import KPZ.Statements.Foundations.Equation
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Weak.SpatialTest
import KPZ.Proofs.Foundations.Flow.Weak.NoiseTest
import KPZ.Proofs.Foundations.Flow.Weak.Drift
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak equation with an independent initial height

Freeze the initial height using its independence of the noise after the
initial time. The adapted version from `FlowBasic` makes the tested equation
measurable in the future noise.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Laplacian

namespace KPZ.Foundations

private theorem prod_mono_right {A B : Type*} (mA : MeasurableSpace A)
    {mB mB' : MeasurableSpace B} (h : mB ≤ mB') : mA.prod mB ≤ mA.prod mB' := by
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono h)

private theorem freeze_periodic_ae {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : MeasurableSpace Ω} (hM : M ≤ m)
    {l : ℝ≥0∞} {h : Ω → Height} (hh : @Measurable Ω Height m inferInstance h) (hp : ∀ᵐ ω ∂P, IsPeriodic l (h ω))
    (hind : Indep (MeasurableSpace.comap h inferInstance) M P)
    {E : Height × Ω → Prop} (hE : MeasurableSet[(inferInstance : MeasurableSpace Height).prod M]
      {p | E p}) (he : ∀ u : Height, IsPeriodic l u → ∀ᵐ ω ∂P, E (u, ω)) :
    ∀ᵐ ω ∂P, E (h ω, ω) := by
  have hid : @Measurable Ω Ω m M id := measurable_id'' hM
  have hind' : @IndepFun Ω Height Ω m inferInstance M h id P := by
    rw [@IndepFun_iff_Indep Ω Height Ω m inferInstance M h id P, MeasurableSpace.comap_id]
    exact hind
  have hm : @Measurable Ω (Height × Ω) m ((inferInstance : MeasurableSpace Height).prod M)
      (fun ω => (h ω, ω)) := @Measurable.prodMk Ω m Height Ω inferInstance M h id hh hid
  have hmap : @Measure.map Ω (Height × Ω) m ((inferInstance : MeasurableSpace Height).prod M)
      (fun ω => (h ω, ω)) P = @Measure.prod Height Ω inferInstance M (@Measure.map Ω Height m inferInstance h P)
        (@Measure.map Ω Ω m M id P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hh.aemeasurable
      (@Measurable.aemeasurable Ω Ω m M id P hid)).1 hind'
  refine (@ae_map_iff Ω (Height × Ω) m ((inferInstance : MeasurableSpace Height).prod M)
    P (fun ω => (h ω, ω)) hm.aemeasurable E hE).1 ?_
  rw [hmap]
  have hhp := (@ae_map_iff Ω Height m inferInstance P h hh.aemeasurable
    (fun u => IsPeriodic l u) (Tools.measurableSet_isPeriodic l)).2 hp
  let : MeasurableSpace Ω := M
  have : IsProbabilityMeasure (@Measure.map Ω Ω m M id P) :=
    (Measure.isProbabilityMeasure_map_iff hid.aemeasurable).2 inferInstance
  refine (Measure.ae_prod_iff_ae_ae hE).2 ?_
  filter_upwards [hhp] with u hu
  exact (ae_map_iff hid.aemeasurable (measurable_prodMk_left hE)).2 (he u hu)

private noncomputable def boundaryTest {l : ℝ≥0∞} (φ : ℝ × Plane → ℝ)
    (q : ℝ) (u : Height) : ℝ :=
  ∫ x in cell l, φ (q, x) * u x

private noncomputable def driftTest {l : ℝ≥0∞} (φ : ℝ × Plane → ℝ) (w : ℝ)
    (q : ℝ) (u : Height) : ℝ :=
  ∫ x in cell l, (flowWeakTimeDeriv φ (q, x) + (Δ fun y => φ (q, y)) x / 2) * u x +
    φ (q, x) * (‖fderiv ℝ u x‖ ^ 2 - w) / 2

private theorem measurable_boundaryTest {l : ℝ≥0∞} {φ : ℝ × Plane → ℝ}
    (hφ : ContDiff ℝ 3 φ) (q : ℝ) : Measurable (boundaryTest (l := l) φ q) :=
  (((hφ.continuous.measurable.comp (measurable_const.prodMk measurable_snd)).mul
    continuous_eval.measurable).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (cell l))).measurable

private theorem measurable_driftTest {l : ℝ≥0∞} {φ : ℝ × Plane → ℝ}
    (hφ : ContDiff ℝ 3 φ) (w : ℝ) : Measurable (fun p : ℝ × Height => driftTest (l := l) φ w p.1 p.2) := by
  have hp : Measurable (fun p : (ℝ × Height) × Plane => (p.1.1, p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hu : Measurable (fun p : (ℝ × Height) × Plane => (p.1.2, p.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have ha := ((flowWeak_timeDeriv_continuous hφ).add
    ((flowWeak_spatialLap_continuous hφ).div_const 2)).measurable.comp hp
  have hb := ((((flowWeak_measurable_fderiv.comp hu).norm.pow_const 2).sub_const w))
  exact (((ha.mul (continuous_eval.measurable.comp hu)).add
    (((hφ.continuous.measurable.comp hp).mul hb).div_const 2)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (cell l))).measurable

/-- The flow solves the KPZ equation tested against a smooth periodic time-space function. -/
public theorem flowWeak_of (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt) : FlowWeak.Stmt := by
  intro η d v l hd hv hdl hlt Ω m P hP ξ hξ s r t hsr hrt h hh hp hind φ hφ hφp
  obtain ⟨g, hg, hdet⟩ := flowWeak_deterministic η hd hv hdl hlt hξ h1 h2 hsr hrt hφ hφp
  refine ⟨g, hg, ?_⟩
  let M := noiseSigma ξ (Ici s ×ˢ (univ : Set Plane))
  let : MeasurableSpace Ω := m
  have hM : M ≤ m := Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hst := hsr.le.trans hrt
  obtain ⟨Ψ, hΨ, hΨeq⟩ := (h2 η d v l hd hv hdl hlt Ω P ξ hξ s t hst).2.1
  have hΨm : Measurable[(inferInstance : MeasurableSpace (ℝ × Height)).prod M] Ψ :=
    hΨ.mono (prod_mono_right _
      (Regional.noiseSigma_mono (prod_mono Icc_subset_Ici_self Subset.rfl))) le_rfl
  have hξg : Measurable[M] (ξ g) := by
    have hsupp : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Ici s ×ˢ (univ : Set Plane) → g p = 0 := by
      filter_upwards [hg] with p hgp hp'
      have hpr : p.1 ∉ Icc r t := fun hmem => hp' ⟨hsr.le.trans hmem.1, mem_univ _⟩
      rw [hgp, indicator_of_notMem hpr, zero_mul, zero_mul]
    exact (comap_measurable (ξ g)).mono (le_iSup₂ (f := fun z _ =>
      MeasurableSpace.comap (ξ z) inferInstance) g hsupp) le_rfl
  let B := boundaryTest (l := l) φ
  let D := driftTest (l := l) φ (pairPotential η d v 0)
  let T : Measure ℝ := volume.restrict (Icc r t)
  let E (p : Height × Ω) : Prop :=
    B t (Ψ ((t, p.1), p.2)) = B r (Ψ ((r, p.1), p.2)) + ξ g p.2 +
      ∫ q, D q (Ψ ((q, p.1), p.2)) ∂T
  have hBm (q : ℝ) : Measurable (B q) := measurable_boundaryTest hφ q
  have hDm : Measurable (fun p : ℝ × Height => D p.1 p.2) := measurable_driftTest hφ _
  have hem : MeasurableSet[(inferInstance : MeasurableSpace Height).prod M] {p | E p} := by
    let : MeasurableSpace Ω := M
    have hΨq (q : ℝ) : Measurable (fun p : Height × Ω => Ψ ((q, p.1), p.2)) :=
      hΨm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hparam : Measurable (fun p : (Height × Ω) × ℝ => Ψ ((p.2, p.1.1), p.1.2)) :=
      hΨm.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)
    exact measurableSet_eq_fun ((hBm t).comp (hΨq t))
      ((((hBm r).comp (hΨq r)).add (hξg.comp measurable_snd)).add
        ((hDm.comp (measurable_snd.prodMk hparam)).stronglyMeasurable.integral_prod_right'
          (ν := T)).measurable)
  have hΨambient : Measurable Ψ := hΨm.mono (prod_mono_right _ hM) le_rfl
  have htime : ∀ᵐ q ∂T, q ∈ Icc r t := ae_restrict_mem measurableSet_Icc
  have hreplace (u : Ω → Height) (hum : Measurable u)
      (hup : ∀ᵐ ω ∂P, IsPeriodic l (u ω)) :
      ∀ᵐ ω ∂P, flow η d v ξ s t (u ω) ω = Ψ ((t, u ω), ω) ∧
        flow η d v ξ s r (u ω) ω = Ψ ((r, u ω), ω) ∧
        ∀ᵐ q ∂T, flow η d v ξ s q (u ω) ω = Ψ ((q, u ω), ω) := by
    have hf := flowWeak_measurable_clamped_flow (ξ := ξ) η hd hv hdl hξ.measurable_uncurry s
    have harg : Measurable (fun p : ℝ × Ω => ((p.1, u p.2), p.2)) :=
      (measurable_fst.prodMk (hum.comp measurable_snd)).prodMk measurable_snd
    have he : ∀ᵐ ω ∂P, ∀ᵐ q ∂T, flow η d v ξ s (max q s) (u ω) ω = Ψ ((q, u ω), ω) :=
      (Measure.ae_ae_comm (μ := T) (ν := P)
      (measurableSet_eq_fun (hf.comp harg) (hΨambient.comp harg))).mp (by
        filter_upwards [htime] with q hq
        have hsq := hsr.le.trans hq.1
        filter_upwards [hΨeq q ⟨hsq, hq.2⟩, hup] with ω hw hu
        simpa only [Function.comp_def, max_eq_left hsq] using hw _ hu)
    filter_upwards [hΨeq t ⟨hst, le_rfl⟩, hΨeq r ⟨hsr.le, hrt⟩, he, hup] with ω ht hr heω hu
    refine ⟨ht _ hu, hr _ hu, ?_⟩
    filter_upwards [htime, heω] with q hq hω
    simpa only [Function.comp_def, max_eq_left (hsr.le.trans hq.1)] using hω
  have hs (u : Ω → Height) (ω : Ω)
      (he : ∀ᵐ q ∂T, flow η d v ξ s q (u ω) ω = Ψ ((q, u ω), ω)) :
      (∫ q, D q (Ψ ((q, u ω), ω)) ∂T) = ∫ q in r..t, D q (flow η d v ξ s q (u ω) ω) := by
    rw [intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae (he.mono fun q hq => congrArg (D q) hq.symm)
  have he (u : Height) (hu : IsPeriodic l u) : ∀ᵐ ω ∂P, E (u, ω) := by
    filter_upwards [hdet u hu, hreplace (fun _ => u) measurable_const (Eventually.of_forall fun _ => hu)]
      with ω hω ⟨ht, hr, hq⟩
    dsimp only [E]
    rw [← ht, ← hr, hs (fun _ => u) ω hq]
    exact hω
  filter_upwards [@freeze_periodic_ae Ω m P hP M hM l h hh hp hind E hem he, hreplace h hh hp] with ω hω ⟨ht, hr, hq⟩
  dsimp only [E] at hω
  rw [← ht, ← hr, hs h ω hq] at hω
  exact hω

end KPZ.Foundations
