module

public import KPZ.Defs.SHF.Kernels
public import KPZ.Defs.Flow
public import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Flow.Future.Shift
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Independence.Restrict
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Noise.PointwiseConvergence
import KPZ.Proofs.Foundations.Profile.Covariance

/-!
# The future configuration of the noise and the flow and kernels read from it

For Step 5 of Proposition 4.1 of the SHF paper (`paper-shf/sections/04-stationary.tex:166-170`:
"the solution after the time `s` is a function of `H_s` and of the noise after `s`").

The *future configuration* of a noise `ξ` is the process `f ↦ ξ(1_{[0,∞)} f)` on all tests
(`readConfig`). From it, a fixed jointly measurable noise process `configNoise E` on the space of
configurations (the series of the values at an orthonormal basis `E` of the tests supported after
the time `0`) agrees almost surely with `ξ` at every test supported after `0`. Hence, almost
surely:
* `config_flow_ae`: the flow of `configNoise E` at the configuration of `ξ` is the flow of `ξ`
  from the time `0`, for all initial heights;
* `config_kernelFlow_ae`: the same for the kernels `𝒵_{a,b}` with `0 ≤ a`.
The configuration is measurable for the noise after `0` (`measurable_readConfig_future`) and its
law does not depend on the white noise (`map_readConfig`).

`futureRegion`, `configNoise`, `readConfig`, `restrict_eq_of_supported`, `config_eval_ae` and
`config_flow_ae` are copies of the private declarations of
`KPZ/Proofs/Foundations/Flow/Future/Joint.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.SHF.TorusProof

open Foundations

/-- The tests supported after the time `0`. -/
public abbrev futureRegion : Set (ℝ × Plane) := Ici 0 ×ˢ univ

variable {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

/-- The noise process on the configurations: the series of the values at the basis `E`. -/
public noncomputable def configNoise (E : Regional.Basis l futureRegion) :
    NoiseSpace l → (NoiseSpace l → ℝ) → ℝ :=
  Noise.seriesVersion E.tests (fun j c => c (E.tests j))

public theorem measurable_configNoise (E : Regional.Basis l futureRegion) :
    Measurable (Function.uncurry (configNoise E)) :=
  Noise.measurable_seriesVersion E.tests (fun j => measurable_pi_apply (E.tests j))

/-- The future configuration `f ↦ ξ(1_{[0,∞)} f)` of a noise. -/
@[expose] public noncomputable def readConfig (ξ : NoiseSpace l → Ω → ℝ) (ω : Ω)
    (f : NoiseSpace l) : ℝ :=
  ξ (restrictTest futureRegion f) ω

theorem restrict_eq_of_supported {f : NoiseSpace l}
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

theorem config_eval_ae (E : Regional.Basis l futureRegion) (hξ : IsWhiteNoise l ξ P)
    {f : NoiseSpace l} (hf : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ futureRegion → f p = 0) :
    ∀ᵐ ω ∂P, configNoise E f (readConfig ξ ω) = ξ f ω := by
  filter_upwards [Noise.ae_tendsto_seriesPartial_of_hasSum hξ
    (Noise.orthogonal_of_orthonormal_nonzero E.orthonormal) (E.expansion f hf)] with ω hw
  apply Noise.seriesVersion_eq
  have he (j : ℕ) := restrict_eq_of_supported (E.vanishes j)
  simpa only [Noise.seriesPartial, readConfig, he, Function.comp_apply] using hw

omit [IsProbabilityMeasure P] in
/-- The configuration is measurable. -/
public theorem measurable_readConfig (hξ : IsWhiteNoise l ξ P) : Measurable (readConfig ξ) :=
  measurable_pi_iff.2 fun _ => hξ.measurable_uncurry.of_uncurry_left

omit [MeasurableSpace Ω] in
/-- The configuration is measurable for the noise after the time `0`. -/
public theorem measurable_readConfig_future :
    Measurable[noiseSigma ξ futureRegion] (readConfig ξ) := by
  let : MeasurableSpace Ω := noiseSigma ξ futureRegion
  refine measurable_pi_iff.2 fun f => Measurable.of_comap_le (?_ :
    MeasurableSpace.comap (ξ (restrictTest futureRegion f)) inferInstance ≤
      noiseSigma ξ futureRegion)
  have hs : MeasurableSet futureRegion := measurableSet_Ici.prod MeasurableSet.univ
  have hz : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ futureRegion →
      restrictTest futureRegion f p = 0 := by
    simpa only [restrictTest, (Lp.memLp f).indicator hs, dite_true, NoiseGen.restrictNoise] using
      NoiseGen.restrictNoise_vanishes hs Subset.rfl f
  exact le_iSup₂ (f := fun (h : NoiseSpace l)
    (_ : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ futureRegion → h p = 0) =>
      MeasurableSpace.comap (ξ h) inferInstance) _ hz

/-- The law of the configuration does not depend on the white noise. -/
public theorem map_readConfig {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ' : NoiseSpace l → Ω' → ℝ} (hξ : IsWhiteNoise l ξ P)
    (hξ' : IsWhiteNoise l ξ' P') : P.map (readConfig ξ) = P'.map (readConfig ξ') := by
  let R : (NoiseSpace l → ℝ) → (NoiseSpace l → ℝ) :=
    fun c f => c (restrictTest futureRegion f)
  have hR : Measurable R :=
    measurable_pi_iff.2 fun f => measurable_pi_apply (restrictTest futureRegion f)
  have he := congrArg (Measure.map R) (noiseLaw l Ω P ξ hξ Ω' P' ξ' hξ')
  rw [Measure.map_map hR (measurable_pi_iff.2 fun _ => hξ.measurable_uncurry.of_uncurry_left),
    Measure.map_map hR (measurable_pi_iff.2 fun _ => hξ'.measurable_uncurry.of_uncurry_left)]
    at he
  exact he

/-- The noise read from the configuration of `ξ`. -/
noncomputable abbrev cfgRead (E : Regional.Basis l futureRegion) (ξ : NoiseSpace l → Ω → ℝ) :
    NoiseSpace l → Ω → ℝ :=
  fun f ω => configNoise E f (readConfig ξ ω)

omit [IsProbabilityMeasure P] in
theorem measurable_cfgRead (E : Regional.Basis l futureRegion) (hξ : IsWhiteNoise l ξ P) :
    Measurable (Function.uncurry (cfgRead E ξ)) :=
  (measurable_configNoise E).comp
    (measurable_fst.prodMk ((measurable_readConfig hξ).comp measurable_snd))

/-- The weights read from the configuration agree with those of `ξ` for active sets after `0`. -/
theorem config_weight_ae (E : Regional.Basis l futureRegion) (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) {a b : ℝ} (ha : 0 ≤ a) (X : Path) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (weight η d v (cfgRead E ξ) (Icc a b) X ω) =
      ENNReal.ofReal (weight η d v ξ (Icc a b) X ω) := by
  have hs : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ futureRegion →
      pathProfile η d v l (Icc a b) X p = 0 := by
    filter_upwards [Profile.ae_profile_eq η hd hv hl measurableSet_Icc measure_Icc_lt_top X]
      with p hp hout
    have hI : p.1 ∉ Icc a b := fun hi => hout ⟨le_trans ha hi.1, mem_univ _⟩
    rw [hp, pathProfileFun, indicator_of_notMem hI, mul_zero, zero_mul]
  filter_upwards [config_eval_ae E hξ hs] with ω hω
  simp only [weight, cfgRead, hω]

/-- The transition kernels read from the configuration agree with those of `ξ`, for each pair
of points. -/
theorem config_transitionKernel_ae (E : Regional.Basis l futureRegion) (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) {a b : ℝ} (ha : 0 ≤ a) (x y : Plane) :
    ∀ᵐ ω ∂P, transitionKernel η d v (cfgRead E ξ) (Icc a b) a b x y ω =
      transitionKernel η d v ξ (Icc a b) a b x y ω := by
  have hw (χ : NoiseSpace l → Ω → ℝ) (hm : Measurable (Function.uncurry χ)) :=
    (Measurability.measurable_weight η hd hv hl hm (I := Icc a b)
      measurableSet_Icc (Metric.isBounded_Icc a b)).ennreal_ofReal
  have : IsProbabilityMeasure (bridge a b x y) := Measurability.isProbabilityMeasure_bridge ..
  have hs := (Measure.ae_ae_comm (μ := bridge a b x y) (ν := P)
    (p := fun X ω => ENNReal.ofReal (weight η d v (cfgRead E ξ) (Icc a b) X ω) =
      ENNReal.ofReal (weight η d v ξ (Icc a b) X ω))
    (measurableSet_eq_fun (hw _ (measurable_cfgRead E hξ)) (hw ξ hξ.measurable_uncurry))).1
    (Eventually.of_forall fun X => config_weight_ae E hd hv hl hξ ha X)
  filter_upwards [hs] with ω hω
  simp only [transitionKernel, inter_self, lintegral_congr_ae hω]

/-- The transition kernel is jointly measurable in the pair of points and the sample point. -/
public theorem measurable_transitionKernel_pair (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {χ : NoiseSpace l → Ω → ℝ} (hχ : Measurable (Function.uncurry χ)) (a b : ℝ) :
    Measurable fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v χ (Icc a b) a b p.1.1 p.1.2 p.2 := by
  have hh : Measurable fun p : (Plane × Plane) × Ω =>
      ENNReal.ofReal (heatKernel (b - a) (p.1.2 - p.1.1)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  have hM := Measurability.measurable_inner η hd hv hl hχ (I := Icc a b) measurableSet_Icc a b
    (G := fun _ => 1) measurable_const
  simp only [one_mul] at hM
  exact hh.mul hM

/-- **The kernels read from the configuration**: almost surely, the kernel `𝒵_{a,b}` of the
noise `configNoise E` at the configuration of `ξ` is that of `ξ`, for `0 ≤ a`. -/
public theorem config_kernelFlow_ae (E : Regional.Basis l futureRegion) (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) {a b : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ ω ∂P, kernelFlow η d v (configNoise E) a b (readConfig ξ ω) =
      kernelFlow η d v ξ a b ω := by
  have hall : ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Plane × Plane)),
      transitionKernel η d v (cfgRead E ξ) (Icc a b) a b z.1 z.2 ω =
        transitionKernel η d v ξ (Icc a b) a b z.1 z.2 ω :=
    (Measure.ae_ae_comm (μ := (volume : Measure (Plane × Plane))) (ν := P)
      (p := fun z ω => transitionKernel η d v (cfgRead E ξ) (Icc a b) a b z.1 z.2 ω =
        transitionKernel η d v ξ (Icc a b) a b z.1 z.2 ω)
      (measurableSet_eq_fun (measurable_transitionKernel_pair hd hv hl
        (measurable_cfgRead E hξ) a b)
        (measurable_transitionKernel_pair hd hv hl hξ.measurable_uncurry a b))).1
      (Eventually.of_forall fun z => config_transitionKernel_ae E hd hv hl hξ ha z.1 z.2)
  filter_upwards [hall] with ω hω
  exact withDensity_congr_ae hω

/-- **The flow read from the configuration** (copy of the private `config_flow_ae` of
`Foundations/Flow/Future/Joint.lean`): almost surely, for every initial height, the flow of
`configNoise E` at the configuration of `ξ` from `0` to `r` is the flow of `ξ`. -/
public theorem config_flow_ae (E : Regional.Basis l futureRegion)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) (r : ℝ) :
    ∀ᵐ ω ∂P, ∀ a : Height,
      flow η d v (configNoise E) 0 r a (readConfig ξ ω) = flow η d v ξ 0 r a ω := by
  by_cases hr : 0 < r
  · have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
    have hkernel (x y : Plane) := config_transitionKernel_ae (η := η) (b := r) E hd hv hl hξ le_rfl x y
    have hm (χ : NoiseSpace l → Ω → ℝ) (hχ : Measurable (Function.uncurry χ)) (y : Plane) :
        Measurable (fun p : Plane × Ω => transitionKernel η d v χ (Icc 0 r) 0 r p.1 y p.2) := by
      have hg : Measurable fun p : Plane × Ω => (((p.1, y) : Plane × Plane), p.2) :=
        (measurable_fst.prodMk measurable_const).prodMk measurable_snd
      have hc := (measurable_transitionKernel_pair (η := η) (d := d) (v := v) hd hv hl hχ 0 r).comp hg
      exact hc
    have hall (y : Plane) : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Plane),
        transitionKernel η d v (cfgRead E ξ) (Icc 0 r) 0 r x y ω =
        transitionKernel η d v ξ (Icc 0 r) 0 r x y ω :=
      (Measure.ae_ae_comm (μ := (volume : Measure Plane)) (ν := P)
        (p := fun x ω => transitionKernel η d v (cfgRead E ξ) (Icc 0 r) 0 r x y ω =
          transitionKernel η d v ξ (Icc 0 r) 0 r x y ω)
        (measurableSet_eq_fun (hm _ (measurable_cfgRead E hξ) y)
        (hm ξ hξ.measurable_uncurry y))).1 (Eventually.of_forall fun x => hkernel x y)
    filter_upwards [ae_all_iff.2 fun n : ℕ => hall (TopologicalSpace.denseSeq Plane n)] with ω hω a
    have he (n : ℕ) : evolve η d v (configNoise E) 0 r a (readConfig ξ ω) (TopologicalSpace.denseSeq Plane n) =
        evolve η d v ξ 0 r a ω (TopologicalSpace.denseSeq Plane n) := by
      have hi := lintegral_congr_ae ((hω n).mono fun x hx =>
        congrArg (fun z : ℝ≥0∞ => z * ENNReal.ofReal (Real.exp (a x))) hx)
      unfold evolve
      rw [ite_eq_left hr, ite_eq_left hr]
      exact congrArg (fun z : ℝ≥0∞ => Real.log z.toReal) hi
    classical
    let reconstruct (u : ℕ → ℝ) : Height :=
      if hu : ∃ a : Height, ∀ n, a (TopologicalSpace.denseSeq Plane n) = u n then hu.choose else 0
    exact congrArg reconstruct (funext he)
  · exact Eventually.of_forall fun ω a => by
      unfold flow
      congr 1
      funext y
      simp only [evolve, ite_eq_right hr]

end KPZ.SHF.TorusProof
