module

public import Phi44.Proofs.P1.OU.StationaryTimeError
public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.P1.OU.ItoTorus

/-!
# Stationary time integrals of the torus process

The recovered Wiener driver gives a jointly measurable representative
of the solution on nonnegative times. This makes the stationary
Gibbs integral bounds applicable after diffusive time rescaling.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Phi44.Proofs

open TorusRev TorusRev.Wiener

variable {L : ℕ} [NeZero L]

private theorem ou_torus_joint_aemeasurable
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 ≤ g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hφ : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (u : ℝ → ℝ≥0) (hu : Measurable u) (μ : Measure ℝ) :
    AEMeasurable (fun z : ℝ × Ω => φ (u z.1) z.2) (μ.prod P) := by
  let Ψ := torusPot L m g
  let hΨ := contDiff_torusPot (L := L) m g
  let hess := torusPot_hess (L := L) m g hg
  let Y := W13D.diffState Ψ hΨ (-m) hess
  let Z := fun w => (WithLp.toLp 2 (φ 0 w), driverPath m g φ w)
  have hZ : AEMeasurable Z P :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hφ.initial_law.aemeasurable).prodMk
      (aemeasurable_driverPath hφ)
  have hYc (w : TorusE L × WienerPath (TorusSite L)) : Continuous (fun t => Y t w) :=
    (Infra.gradientDiffusionPath Ψ hΨ (-m) hess w.1 (√2 • w.2)).continuous
  have hYm : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hYc (W13D.measurable_diffState Ψ hΨ (-m) hess)
  have hGood : ∀ᵐ w ∂P, ∀ t : ℝ≥0, WithLp.toLp 2 (φ t w) = Y t (Z w) := by
    filter_upwards [hφ.continuous] with w hw t
    exact toLp_eq_gradientDiffusionPath hg hw t
  have hh := ((PiLp.continuous_ofLp 2 _).measurable.comp hYm).comp_aemeasurable
    ((hu.comp measurable_fst).aemeasurable.prodMk (hZ.comp_snd (μ := μ)))
  refine hh.congr ?_
  have h := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae hGood
  filter_upwards [h] with z hz
  exact (congrArg WithLp.ofLp (hz (u z.1))).symm

/-- A bound for the mean absolute value of a continuous Gibbs error
also bounds its integral on any slab of the stationary rescaled torus
process. -/
public theorem ou_torus_time_error_le
    (hRev : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hφ : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {r t δ : ℝ} (hrt : r ≤ t) (u : ℝ → ℝ≥0) (hu : Measurable u)
    (f : ℝ × TorusField L → ℝ) (hf : Continuous f)
    (hfint : ∀ s ∈ Icc r t, Integrable (fun z => f (s, z)) (torusGibbs L m g))
    (hδ : ∀ s ∈ Icc r t, (∫ z, |f (s, z)| ∂torusGibbs L m g) ≤ δ) :
    let V := fun w => ∫ s in r..t, f (s, φ (u s) w)
    Integrable V P ∧ (∫ w, |V w| ∂P) ≤ (t - r) * δ := by
  have hLaw (s : ℝ) := (hRev L m g hg Ω P ξ φ hφ).1 (u s) (NNReal.coe_nonneg _)
  have hJoint := ou_torus_joint_aemeasurable hg.le hφ u hu (volume.restrict (Ioc r t))
  exact ou_stationary_time_error_le hrt (fun s => φ (u s)) (fun s z => f (s, z))
    (fun s _ => (hLaw s).aemeasurable) (fun s _ => (hLaw s).map_eq)
    (hf.measurable.comp_aemeasurable (measurable_fst.aemeasurable.prodMk hJoint)).aestronglyMeasurable
    hfint hδ

end Phi44.Proofs
