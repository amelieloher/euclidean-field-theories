module

public import Phi44Eps.Defs.P1b.Langevin
public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The law of the initial field and of the path of the noise

The noise `W` of the diffusion is, for almost every sample, a continuous path `noiseDriver W ω` in the Euclidean
space `ℝ^X`. Its law is the Wiener measure, and it is independent of the initial field: the pair has the product
law. Background for paper `paper/phi44eps.tex`, lines 357, 5673, 6137.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps.Proofs.Reversible

variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω] {P : Measure Ω} {W : X → ℝ≥0 → Ω → ℝ}

open Classical in
/-- The path of the noise in the Euclidean space, and `0` where the noise has a discontinuous path. -/
public noncomputable def noiseDriver (W : X → ℝ≥0 → Ω → ℝ) (ω : Ω) : Wiener.WienerPath X :=
  if h : ∀ x, Continuous fun t => W x t ω then
    ⟨fun t => WithLp.toLp 2 fun x => W x t ω, (PiLp.continuous_toLp 2 _).comp (continuous_pi h)⟩
  else 0

omit [MeasurableSpace Ω] in
public theorem noiseDriver_apply {ω : Ω} (h : ∀ x, Continuous fun t => W x t ω) (t : ℝ≥0) :
    noiseDriver W ω t = WithLp.toLp 2 fun x => W x t ω := by
  simp only [noiseDriver, h, implies_true, ↓reduceDIte, ContinuousMap.coe_mk]

public theorem ae_continuous_noise (hW : IsSiteNoise W P) : ∀ᵐ ω ∂P, ∀ x, Continuous fun t => W x t ω :=
  ae_all_iff.2 fun x => (hW.brownian x).cont

public theorem aemeasurable_noiseDriver (hW : IsSiteNoise W P) : AEMeasurable (noiseDriver W) P := by
  refine NullMeasurable.aemeasurable ?_
  have h (t : ℝ≥0) : NullMeasurable (fun ω => noiseDriver W ω t) P := by
    have h1 : AEMeasurable (fun ω => WithLp.toLp 2 fun x => W x t ω) P :=
      (PiLp.continuous_toLp 2 fun _ : X => ℝ).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun x => (hW.brownian x).aemeasurable t)
    refine (h1.congr ?_).nullMeasurable
    filter_upwards [ae_continuous_noise hW] with ω hω using (noiseDriver_apply hω t).symm
  exact (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω P)).2 h

/-- The path of the noise has the Wiener law. -/
public theorem map_noiseDriver (hW : IsSiteNoise W P) : P.map (noiseDriver W) = Wiener.wienerMeasure X := by
  refine (Wiener.isWienerLaw_iff X).1 (Wiener.isStandard_map_of_brownian hW.brownian hW.indep
    (aemeasurable_noiseDriver hW) ?_).isWienerLaw
  filter_upwards [ae_continuous_noise hW] with ω hω t i
  rw [noiseDriver_apply hω]

/-- The law of the pair of a function of the initial field and the path of the noise is a product. -/
public theorem map_initial_noiseDriver [IsProbabilityMeasure P] {μ : Measure (X → ℝ)} {φ₀ : Ω → X → ℝ}
    (h : IsNoiseWithInitialField μ W φ₀ P) {S : (X → ℝ) → EuclideanSpace ℝ X} (hS : Measurable S) :
    AEMeasurable (fun ω => (S (φ₀ ω), noiseDriver W ω)) P ∧
      P.map (fun ω => (S (φ₀ ω), noiseDriver W ω)) = (μ.map S).prod (Wiener.wienerMeasure X) := by
  have hG := aemeasurable_noiseDriver h.noise
  have h0 : AEMeasurable (fun ω => S (φ₀ ω)) P := hS.comp_aemeasurable h.initial_law.aemeasurable
  refine ⟨h0.prodMk hG, ?_⟩
  let T : (X → ℝ≥0 → ℝ) → ℝ≥0 → EuclideanSpace ℝ X := fun w t => WithLp.toLp 2 fun x => w x t
  have hT : Measurable T := measurable_pi_iff.2 fun t =>
    (PiLp.continuous_toLp 2 fun _ : X => ℝ).measurable.comp
      (measurable_pi_iff.2 fun x => (measurable_pi_apply t).comp (measurable_pi_apply x))
  have hind : IndepFun (fun ω => S (φ₀ ω)) (fun ω => (noiseDriver W ω : ℝ≥0 → EuclideanSpace ℝ X)) P := by
    refine (h.indep.comp hS hT).congr Filter.EventuallyEq.rfl ?_
    filter_upwards [ae_continuous_noise h.noise] with ω hω
    funext t
    exact (noiseDriver_apply hω t).symm
  have hind' : IndepFun (fun ω => S (φ₀ ω)) (noiseDriver W) P := by
    rw [IndepFun_iff_Indep] at hind ⊢
    have e : (ContinuousMap.measurableSpace : MeasurableSpace (Wiener.WienerPath X)) = _ :=
      Wiener.measurableSpace_eq_comap_coe
    rw [e, MeasurableSpace.comap_comp]
    exact hind
  rw [(indepFun_iff_map_prod_eq_prod_map_map h0 hG).1 hind', map_noiseDriver h.noise,
    ← h.initial_law.map_eq, AEMeasurable.map_map_of_aemeasurable hS.aemeasurable h.initial_law.aemeasurable]
  rfl

end Phi44Eps.Proofs.Reversible
