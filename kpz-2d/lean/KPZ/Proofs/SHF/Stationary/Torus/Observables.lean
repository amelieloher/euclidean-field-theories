module

public import KPZ.Proofs.SHF.Stationary.Torus.Config
public import KPZ.Defs.SHF.Stationary
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.SHF.Stationary.Proposition.Tight
import KPZ.Proofs.SHF.Stationary.Proposition.StartIndep
import KPZ.Proofs.SHF.TheoremB.Measurability

/-!
# The observables of Theorem A(iii) as one functional of the start and the configuration

For Step 5 of Proposition 4.1 (`paper-shf/sections/04-stationary.tex:166-170`). On the space
`Height × Config l` of (initial heights, future configurations of the noise) the noise
`configNoise (basisE l)` drives:

* `cfgHeight t (h, c)`: the flow from `h` at time `0` to time `t`;
* `cfgFlow a b (h, c)`: the kernel `𝒵_{a,b}`;
* `cfgObs R j`: the observable `j` of Theorem A(iii) (`stationaryObs`) of the measures
  `e^{H_t - F_{R²}(H_0, 0)} dx` (`heightMeasure`) of these heights and of these kernels.

Every `cfgObs R j` is measurable (`measurable_cfgObs`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TorusProof

open Foundations

/-- The future configurations of the noises of `𝕋_l`. -/
public abbrev Config (l : ℝ≥0∞) : Type := NoiseSpace l → ℝ

/-- A fixed orthonormal basis of the tests supported after the time `0`. -/
public noncomputable def basisE (l : ℝ≥0∞) : Regional.Basis l futureRegion :=
  Classical.choice (Regional.basis_nonempty futureRegion)

variable (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)

/-- The flow from the initial height `h` at time `0` to time `t`, driven by the noise read from
the configuration `c`. -/
@[expose] public noncomputable def cfgHeight (t : ℝ) (p : Height × Config l) : Height :=
  flow η d v (configNoise (basisE l)) 0 t p.1 p.2

/-- The kernels `𝒵_{a,b}` driven by the noise read from the configuration. -/
@[expose] public noncomputable def cfgFlow : Flow (Height × Config l) :=
  fun a b p => kernelFlow η d v (configNoise (basisE l)) a b p.2

/-- The observables of Theorem A(iii) of the measures `e^{H_t - F_{R²}(H_0, 0)} dx` of the
heights `cfgHeight` and of the kernels `cfgFlow`. -/
@[expose] public noncomputable def cfgObs (R : ℝ) : StationaryObs → Height × Config l → ℝ :=
  stationaryObs (fun t => heightMeasure (cfgHeight η d v l) R t) (cfgFlow η d v l)

variable {η d v l}

/-- The flow does nothing before its start. -/
public theorem flow_of_le {Ω : Type*} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ) {s t : ℝ}
    (hts : t ≤ s) (h : Height) (ω : Ω) : flow η d v ξ s t h ω = h := by
  ext y
  have he : evolve η d v ξ s t h ω = h := by
    funext x
    simp only [evolve, ite_eq_right_iff]
    exact fun h' => absurd h' (not_lt.2 hts)
  unfold flow
  rw [he, toHeight_of_continuous h.continuous]

/-- The heights `cfgHeight t` are measurable. -/
public theorem measurable_cfgHeight (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (t : ℝ) : Measurable (cfgHeight η d v l t) := by
  by_cases ht : 0 ≤ t
  · have hj := (jointTime η d v l hd hv hdl (Config l) (configNoise (basisE l))
      (measurable_configNoise (basisE l)) 0).2.2
    have hg : Measurable fun p : Height × Config l => (((⟨t, ht⟩ : Ici (0 : ℝ)), p.1), p.2) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact hj.comp hg
  · have he : cfgHeight η d v l t = Prod.fst := by
      funext p
      exact flow_of_le _ (le_of_lt (not_le.1 ht)) p.1 p.2
    rw [he]
    exact measurable_fst

/-- The kernels `cfgFlow a b` are random measures. -/
public theorem measurable_cfgFlow (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (a b : ℝ) :
    Measurable (cfgFlow η d v l a b) := by
  have hk := measurable_transitionKernel_pair (η := η) (d := d) (v := v) hd hv hl
    (measurable_configNoise (basisE l)) a b
  have hg : Measurable fun q : (Plane × Plane) × (Height × Config l) => (q.1, q.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hk' := hk.comp hg
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hi := hk'.lintegral_prod_left' (μ := volume.restrict A)
  convert hi using 1
  funext p
  change (volume.withDensity _) A = _
  rw [withDensity_apply _ hA]
  rfl

/-- The observables of Theorem A(iii) of random measures and a random flow are measurable. -/
public theorem measurable_stationaryObs {Ω : Type*} [MeasurableSpace Ω]
    {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} (hν : ∀ t, Measurable (ν t))
    (hZ : ∀ s t, Measurable (Z s t)) (j : StationaryObs) :
    Measurable (stationaryObs ν Z j) := by
  rcases j with q | q | q
  · exact (StationaryProof.measurable_integral_measure (map_continuous q.2).measurable).comp
      (hν q.1)
  · exact ((TheoremBProof.measurable_heatMass_uncurry q.2.1).comp
      ((hν q.1).prodMk measurable_const)).ennreal_toReal
  · exact StationaryProof.measurable_flowPairings hZ q.1

/-- **The observables read from the start and the configuration are measurable.** -/
public theorem measurable_cfgObs (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (R : ℝ) (j : StationaryObs) : Measurable (cfgObs η d v l R j) :=
  measurable_stationaryObs
    (fun t => StationaryProof.measurable_heightMeasure (measurable_cfgHeight hd hv hdl) R t)
    (measurable_cfgFlow hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)) j

end KPZ.SHF.TorusProof
