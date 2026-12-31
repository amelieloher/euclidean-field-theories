module

public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Future.Shift
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Independence.Restrict
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Noise.PointwiseConvergence
import KPZ.Proofs.Foundations.Profile.Covariance

/-!
# Joint law of the initial height, the flow and the future noise

The flow at finitely many times is a common measurable function of the
initial height and a regional noise configuration. A series in supported
tests agrees at each bridge profile. Fubini gives agreement of the
Cole–Hopf reconstruction simultaneously at all starts, using the countable
dense set of end points in the definition of the height.
-/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations.Future

private abbrev futureRegion : Set (ℝ × Plane) := Ici 0 ×ˢ univ

variable {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

private noncomputable def configNoise (E : Regional.Basis l futureRegion) :
    NoiseSpace l → (NoiseSpace l → ℝ) → ℝ :=
  Noise.seriesVersion E.tests (fun j c => c (E.tests j))

private theorem measurable_configNoise (E : Regional.Basis l futureRegion) :
    Measurable (Function.uncurry (configNoise E)) :=
  Noise.measurable_seriesVersion E.tests (fun j => measurable_pi_apply (E.tests j))

private noncomputable abbrev readConfig (ξ : NoiseSpace l → Ω → ℝ) (ω : Ω) (f : NoiseSpace l) : ℝ :=
  ξ (restrictTest futureRegion f) ω

private theorem restrict_eq_of_supported {f : NoiseSpace l}
    (hf : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ futureRegion → f p = 0) :
    restrictTest futureRegion f = f := by
  have hs : MeasurableSet futureRegion := measurableSet_Ici.prod MeasurableSet.univ
  simp only [restrictTest, (Lp.memLp f).indicator hs, dite_true]
  apply Lp.ext
  filter_upwards [NoiseGen.restrictNoise_coeFn futureRegion hs f, hf] with p hp hz
  change NoiseGen.restrictNoise futureRegion hs f p = _
  rw [hp]
  by_cases hm : p ∈ futureRegion
  · exact indicator_of_mem hm _
  · rw [indicator_of_notMem hm, hz hm]

private theorem config_eval_ae (E : Regional.Basis l futureRegion) (hξ : IsWhiteNoise l ξ P)
    {f : NoiseSpace l} (hf : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ futureRegion → f p = 0) :
    ∀ᵐ ω ∂P, configNoise E f (readConfig ξ ω) = ξ f ω := by
  filter_upwards [Noise.ae_tendsto_seriesPartial_of_hasSum hξ
    (Noise.orthogonal_of_orthonormal_nonzero E.orthonormal) (E.expansion f hf)] with ω hw
  apply Noise.seriesVersion_eq
  have he (j : ℕ) := restrict_eq_of_supported (E.vanishes j)
  simpa only [Noise.seriesPartial, readConfig, he, Function.comp_apply] using hw

private theorem config_flow_ae (E : Regional.Basis l futureRegion)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) (r : ℝ) :
    ∀ᵐ ω ∂P, ∀ a : Height,
      flow η d v (configNoise E) 0 r a (readConfig ξ ω) = flow η d v ξ 0 r a ω := by
  by_cases hr : 0 < r
  · have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
    have hc : Measurable (readConfig ξ) :=
      measurable_pi_iff.2 fun _ => hξ.measurable_uncurry.of_uncurry_left
    have hw (χ : NoiseSpace l → Ω → ℝ) (hm : Measurable (Function.uncurry χ)) :=
      (Measurability.measurable_weight η hd hv hl hm (I := Icc 0 r)
        measurableSet_Icc (Metric.isBounded_Icc 0 r)).ennreal_ofReal
    let ζ : NoiseSpace l → Ω → ℝ := fun f ω => configNoise E f (readConfig ξ ω)
    have hζ : Measurable (Function.uncurry ζ) :=
      (measurable_configNoise E).comp (measurable_fst.prodMk (hc.comp measurable_snd))
    have hwt (X : Path) : ∀ᵐ ω ∂P, ENNReal.ofReal (weight η d v ζ (Icc 0 r) X ω) =
        ENNReal.ofReal (weight η d v ξ (Icc 0 r) X ω) := by
      have hs : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ futureRegion → pathProfile η d v l (Icc 0 r) X p = 0 := by
        filter_upwards [Profile.ae_profile_eq η hd hv hl measurableSet_Icc measure_Icc_lt_top X]
          with p hp hout
        have hI : p.1 ∉ Icc (0 : ℝ) r := fun hi => hout ⟨hi.1, mem_univ _⟩
        rw [hp, pathProfileFun, indicator_of_notMem hI, mul_zero, zero_mul]
      filter_upwards [config_eval_ae E hξ hs] with ω hω
      simp only [weight, ζ, hω]
    have hkernel (x y : Plane) : ∀ᵐ ω ∂P,
        transitionKernel η d v ζ (Icc 0 r) 0 r x y ω =
        transitionKernel η d v ξ (Icc 0 r) 0 r x y ω := by
      have : IsProbabilityMeasure (bridge 0 r x y) := Measurability.isProbabilityMeasure_bridge ..
      have hs := (Measure.ae_ae_comm (μ := bridge 0 r x y) (ν := P)
        (p := fun X ω => ENNReal.ofReal (weight η d v ζ (Icc 0 r) X ω) =
          ENNReal.ofReal (weight η d v ξ (Icc 0 r) X ω))
        (measurableSet_eq_fun (hw ζ hζ) (hw ξ hξ.measurable_uncurry))).1
        (Eventually.of_forall hwt)
      filter_upwards [hs] with ω hω
      simp only [transitionKernel, inter_self, lintegral_congr_ae hω]
    have hm (χ : NoiseSpace l → Ω → ℝ) (hχ : Measurable (Function.uncurry χ)) (y : Plane) :
        Measurable (fun p : Plane × Ω => transitionKernel η d v χ (Icc 0 r) 0 r p.1 y p.2) := by
      let embed (p : Plane × Ω) : (Ioi (0 : ℝ) × Plane × Plane) × Ω :=
        ((⟨r, hr⟩, p.1, y), p.2)
      have he : Measurable embed :=
        (measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
      have hk := (jointTime η d v l hd hv hdl Ω χ hχ 0).2.1
      exact hk.comp (f := embed) he
    have hall (y : Plane) : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Plane),
        transitionKernel η d v ζ (Icc 0 r) 0 r x y ω =
        transitionKernel η d v ξ (Icc 0 r) 0 r x y ω :=
      (Measure.ae_ae_comm (μ := (volume : Measure Plane)) (ν := P)
        (p := fun x ω => transitionKernel η d v ζ (Icc 0 r) 0 r x y ω =
          transitionKernel η d v ξ (Icc 0 r) 0 r x y ω) (measurableSet_eq_fun (hm ζ hζ y)
        (hm ξ hξ.measurable_uncurry y))).1 (Eventually.of_forall fun x => hkernel x y)
    filter_upwards [ae_all_iff.2 fun n : ℕ => hall (denseSeq Plane n)] with ω hω a
    have he (n : ℕ) : evolve η d v (configNoise E) 0 r a (readConfig ξ ω) (denseSeq Plane n) =
        evolve η d v ξ 0 r a ω (denseSeq Plane n) := by
      have hi := lintegral_congr_ae ((hω n).mono fun x hx =>
        congrArg (fun z : ℝ≥0∞ => z * ENNReal.ofReal (Real.exp (a x))) hx)
      unfold evolve
      rw [ite_eq_left hr, ite_eq_left hr]
      exact congrArg (fun z : ℝ≥0∞ => Real.log z.toReal) hi
    classical
    let reconstruct (u : ℕ → ℝ) : Height :=
      if hu : ∃ a : Height, ∀ n, a (denseSeq Plane n) = u n then hu.choose else 0
    exact congrArg reconstruct (funext he)
  · exact Eventually.of_forall fun ω a => by
      unfold flow
      congr 1
      funext y
      simp only [evolve, ite_eq_right hr]

private noncomputable def jointFromConfig (η : Mollifier) (d v : ℝ)
    (E : Regional.Basis l futureRegion) {k : ℕ} (r : Fin k → ℝ)
    (p : Height × (NoiseSpace l → ℝ)) :
    Height × (Fin k → Height) × (NoiseSpace l → ℝ) :=
  (p.1, (fun i => flow η d v (configNoise E) 0 (r i) p.1 p.2), p.2)

private theorem measurable_jointFromConfig (E : Regional.Basis l futureRegion)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Measurable (jointFromConfig η d v E r) :=
  measurable_fst.prodMk ((measurable_pi_iff.2 fun i =>
    (jointTime η d v l hd hv hdl _ _ (measurable_configNoise E) 0).2.2.comp
      ((measurable_const (a := (⟨r i, hr i⟩ : Ici (0 : ℝ)))).prodMk measurable_fst |>.prodMk
        measurable_snd)).prodMk measurable_snd)

private theorem map_joint (E : Regional.Basis l futureRegion) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) (s : ℝ)
    {H : Ω → Height} (hH : Measurable H)
    (hi : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici s ×ˢ univ)) P)
    {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 ≤ r i) :
    P.map (fun ω => (H ω, (fun i => flow η d v ξ s (s + r i) (H ω) ω),
      readConfig (shiftNoiseToZero ξ s) ω)) =
    ((P.map H).prod (P.map (readConfig (shiftNoiseToZero ξ s)))).map
      (jointFromConfig η d v E r) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let c := readConfig (shiftNoiseToZero ξ s)
  have hc' : Measurable[noiseSigma ξ (Ici s ×ˢ univ)] c := futureConfig_measurable hl hξ s
  have hc : Measurable c := hc'.mono (Regional.noiseSigma_le hξ) le_rfl
  have hind : IndepFun H c P :=
    indep_of_indep_of_le_right hi hc'.comap_le
  rw [← hind.map_prod_eq_prod_map_map hH.aemeasurable hc.aemeasurable,
    Measure.map_map (measurable_jointFromConfig E hd hv hdl r hr) (hH.prodMk hc)]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.2 fun i => config_flow_ae (η := η) E hd hv hdl
    (shiftNoiseToZero_white hl hξ s) (r i)] with ω hω
  refine congrArg (fun z : Fin k → Height => (H ω, z, c ω)) (funext fun i => ?_)
  rw [← flow_shift_to_zero (η := η) hd hv hl hξ.measurable_uncurry s (r i) (hr i)]
  exact (hω i (H ω)).symm

public theorem _root_.KPZ.Foundations.flowLaw_partJointNoise_of : FlowLaw.partJointNoise.Stmt := by
  intro η d v l hd hv hdl _ Ω _ P _ ξ hξ Ω' _ P' _ ξ' hξ' s s' H H' hH hH' hh _ hi hi' k r hr
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨E⟩ := Regional.basis_nonempty (l := l) futureRegion
  change P.map (fun ω => (H ω, (fun i => flow η d v ξ s (s + r i) (H ω) ω),
    readConfig (shiftNoiseToZero ξ s) ω)) =
    P'.map (fun ω => (H' ω, (fun i => flow η d v ξ' s' (s' + r i) (H' ω) ω),
      readConfig (shiftNoiseToZero ξ' s') ω))
  rw [map_joint E hd hv hdl hξ.toIsWhiteNoise s hH hi r hr,
    map_joint E hd hv hdl hξ'.toIsWhiteNoise s' hH' hi' r hr, hh]
  let R : (NoiseSpace l → ℝ) → (NoiseSpace l → ℝ) :=
    fun c f => c (restrictTest futureRegion f)
  have hR : Measurable R := measurable_pi_iff.2 fun f => measurable_pi_apply (restrictTest futureRegion f)
  have h₁ := shiftNoiseToZero_white hl hξ.toIsWhiteNoise s
  have h₂ := shiftNoiseToZero_white hl hξ'.toIsWhiteNoise s'
  have he := congrArg (Measure.map R) (noiseLaw l Ω P _ h₁ Ω' P' _ h₂)
  rw [Measure.map_map hR (measurable_pi_iff.2 fun _ => h₁.measurable_uncurry.of_uncurry_left),
    Measure.map_map hR (measurable_pi_iff.2 fun _ => h₂.measurable_uncurry.of_uncurry_left)] at he
  rw [show P.map (readConfig (shiftNoiseToZero ξ s)) =
      P'.map (readConfig (shiftNoiseToZero ξ' s')) from he]

end KPZ.Foundations.Future
