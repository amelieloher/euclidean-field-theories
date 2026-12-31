module

public import Phi44.Proofs.S1314.TorusRev.DriverPath
public import Phi44.Proofs.S1314.TorusRev.NoiseGauss
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Basic

/-!
# The law of the initial field and of the driver of a torus Langevin solution

For a solution `φ` of the torus Langevin equation (`IsTorusLangevinSolution`), the driver
`B = driverPath φ` is a.s. equal at every fixed time to the values `ξ(1_{[0,t]×{x}})` of the
white noise, it is almost everywhere measurable, it has the Wiener law, and it is independent of
the initial field (which is independent of the values of the noise on `L²`). Hence the pair
`(φ(0), B)` has the law `μ ⊗ W`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Phi44.Proofs.TorusRev

section PathMeasure

variable {ι : Type*} [Fintype ι]

/-- A finite measure on paths is determined by its finite-dimensional laws. -/
theorem wienerPath_measure_ext {μ ν : Measure (Wiener.WienerPath ι)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ I : Finset ℝ≥0, μ.map (fun γ : Wiener.WienerPath ι => I.restrict (fun t => γ t)) =
      ν.map (fun γ : Wiener.WienerPath ι => I.restrict (fun t => γ t))) : μ = ν := by
  refine Wiener.ext_of_map_coe ?_
  have hm : ∀ m : Measure (Wiener.WienerPath ι),
      AEMeasurable (fun (γ : Wiener.WienerPath ι) (t : ℝ≥0) => γ t) m :=
    fun m => (measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable).aemeasurable
  have h1 := isProjectiveLimit_map (P := μ) (X := fun (t : ℝ≥0) (γ : Wiener.WienerPath ι) => γ t)
    (hm μ)
  have h2 := isProjectiveLimit_map (P := ν) (X := fun (t : ℝ≥0) (γ : Wiener.WienerPath ι) => γ t)
    (hm ν)
  have e : (fun I : Finset ℝ≥0 =>
      μ.map (fun γ : Wiener.WienerPath ι => I.restrict (fun t => γ t))) =
      fun I => ν.map (fun γ : Wiener.WienerPath ι => I.restrict (fun t => γ t)) := funext h
  rw [e] at h1
  exact h1.unique h2

end PathMeasure

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m g : ℝ}
  {μ : Measure (TorusField L)} {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}

/-- The values `x ↦ ξ(1_{[0,t]×{x}})` of the noise at time `t`. -/
def noiseVec (ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ) (t : ℝ) (ω : Ω) : TorusE L :=
  WithLp.toLp 2 fun x => ξ (torusTimeSiteIndicator t x) ω

/-- The vector of the noise values at the times of `I`, as a function of the `L²` coordinates. -/
def noiseCoordVec (L : ℕ) [NeZero L] (I : Finset ℝ≥0)
    (c : NoiseTest (torusNoiseIntensity L) → ℝ) : I → TorusE L :=
  fun t => WithLp.toLp 2 fun x => c ⟨torusTimeSiteIndicator (t : ℝ) x,
    memLp_torusTimeSiteIndicator _ _⟩

theorem measurable_noiseCoordVec (I : Finset ℝ≥0) : Measurable (noiseCoordVec L I) :=
  measurable_pi_iff.2 fun _ =>
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

theorem aemeasurable_noiseVec (hξ : IsWhiteNoise (torusNoiseIntensity L) ξ P) (t : ℝ) :
    AEMeasurable (noiseVec ξ t) P :=
  (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
    (AEMeasurable.of_eval fun x => (hξ.hasLaw _ (memLp_torusTimeSiteIndicator t x)).aemeasurable)

theorem driverPath_eval_ae (hsol : IsTorusLangevinSolution L m g μ ξ φ P) (t : ℝ≥0) :
    (fun ω => driverPath m g φ ω t) =ᵐ[P] noiseVec ξ t := by
  have h : ∀ x, ∀ᵐ ω ∂P, φ t ω x = φ 0 ω x + (∫ s in (0 : ℝ)..t, torusLangevinDrift L m g (φ s ω) x) +
      √2 * ξ (torusTimeSiteIndicator t x) ω := fun x => hsol.integral_eq t t.2 x
  filter_upwards [hsol.continuous, ae_all_iff.2 h] with ω hω he
  rw [driverPath_apply hω]
  ext x
  simp only [rawDriver, noiseVec, driftIntegral]
  rw [he x]
  field_simp
  ring

private theorem tendsto_ceil_div (t : ℝ≥0) :
    Tendsto (fun n : ℕ => ((⌈(t : ℝ) * (n + 1)⌉₊ : ℝ≥0) / ((n : ℝ≥0) + 1))) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  have hup : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (t : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_) (fun n => ?_)
  · have hn : (0 : ℝ) < n + 1 := by positivity
    rw [le_div_iff₀ hn]
    exact Nat.le_ceil _
  · have hn : (0 : ℝ) < n + 1 := by positivity
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ t * (n + 1) by positivity)
    rw [div_le_iff₀ hn]
    have : ((t : ℝ) + 1 / (n + 1)) * (n + 1) = t * (n + 1) + 1 := by field_simp
    rw [this]
    exact hc.le

/-- The driver of a solution is almost everywhere measurable. -/
theorem aemeasurable_driverPath (hsol : IsTorusLangevinSolution L m g μ ξ φ P) :
    AEMeasurable (driverPath m g φ) P := by
  classical
  let d : ℕ → ℕ → ℝ≥0 := fun k n => (k : ℝ≥0) / ((n : ℝ≥0) + 1)
  have hY : ∀ k n, AEMeasurable (fun ω => driverPath m g φ ω (d k n)) P := fun k n =>
    (aemeasurable_noiseVec hsol.noise _).congr (driverPath_eval_ae hsol (d k n)).symm
  let Y := fun k n => (hY k n).mk
  have hYm : ∀ k n, Measurable (Y k n) := fun k n => (hY k n).measurable_mk
  have hgood : ∀ᵐ ω ∂P, GoodPath φ ω ∧ ∀ k n, driverPath m g φ ω (d k n) = Y k n ω := by
    filter_upwards [hsol.continuous,
      ae_all_iff.2 fun k => ae_all_iff.2 fun n => (hY k n).ae_eq_mk] with ω h1 h2
    exact ⟨h1, h2⟩
  set N := {ω | ¬(GoodPath φ ω ∧ ∀ k n, driverPath m g φ ω (d k n) = Y k n ω)}
  have hN : P N = 0 := ae_iff.1 hgood
  set S := (toMeasurable P N)ᶜ
  have hSm : MeasurableSet S := (measurableSet_toMeasurable P N).compl
  have hSgood : ∀ ω ∈ S, GoodPath φ ω ∧ ∀ k n, driverPath m g φ ω (d k n) = Y k n ω := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable P N h)
  have hSae : ∀ᵐ ω ∂P, ω ∈ S := by
    rw [ae_iff]
    simp only [S, mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable, hN]
  let G : Ω → Wiener.WienerPath (TorusSite L) := fun ω => if ω ∈ S then driverPath m g φ ω else 0
  refine ⟨G, ContinuousMap.measurable_iff_eval.2 fun t => ?_, ?_⟩
  · let k : ℕ → ℕ := fun n => ⌈(t : ℝ) * (n + 1)⌉₊
    let f : ℕ → Ω → TorusE L := fun n ω => if ω ∈ S then Y (k n) n ω else 0
    refine measurable_of_tendsto_metrizable (f := f)
      (fun n => Measurable.ite hSm (hYm _ _) measurable_const) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ S
    · simp only [f, G, hω, ↓reduceIte]
      have e : ∀ n, Y (k n) n ω = driverPath m g φ ω (d (k n) n) := fun n =>
        ((hSgood ω hω).2 (k n) n).symm
      simp only [e]
      exact ((driverPath m g φ ω).continuous.tendsto t).comp (tendsto_ceil_div t)
    · simp only [f, G, hω, ↓reduceIte, ContinuousMap.zero_apply]
      exact tendsto_const_nhds
  · filter_upwards [hSae] with ω hω
    simp [G, hω]

/-- The finite-dimensional laws of the driver are those of the Wiener measure. -/
theorem driverPath_fdd (hsol : IsTorusLangevinSolution L m g μ ξ φ P) [IsProbabilityMeasure P]
    (I : Finset ℝ≥0) :
    P.map (fun ω => I.restrict fun t => driverPath m g φ ω t) =
      (Wiener.wienerMeasure (TorusSite L)).map
        (fun γ : Wiener.WienerPath (TorusSite L) => I.restrict fun t => γ t) := by
  classical
  have hae : (fun ω => I.restrict fun t => driverPath m g φ ω t) =ᵐ[P]
      fun ω (t : I) => noiseVec ξ t ω := by
    filter_upwards [ae_all_iff.2 fun t : I => driverPath_eval_ae hsol t.1] with ω hω
    funext t
    exact hω t
  rw [Measure.map_congr hae]
  let I' : Finset (TorusSite L × ℝ≥0) := Finset.univ ×ˢ I
  have hmem : ∀ (x : TorusSite L) (t : I), (x, t.1) ∈ I' := fun x t =>
    Finset.mem_product.2 ⟨Finset.mem_univ _, t.2⟩
  let Gm : (I' → ℝ) → (I → TorusE L) := fun v t => WithLp.toLp 2 fun x => v ⟨(x, t.1), hmem x t⟩
  have hGm : Measurable Gm := measurable_pi_iff.2 fun t =>
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun x => measurable_pi_apply _)
  have hV : AEMeasurable (fun ω (p : I') => ξ (torusTimeSiteIndicator (p.1.2 : ℝ) p.1.1) ω) P :=
    AEMeasurable.of_eval fun p =>
      (hsol.noise.hasLaw _ (memLp_torusTimeSiteIndicator _ _)).aemeasurable
  have hVW : Measurable
      (fun (γ : Wiener.WienerPath (TorusSite L)) (p : I') => γ p.1.2 p.1.1) :=
    Measurable.of_eval fun p => Wiener.measurable_eval_coord p.1.2 p.1.1
  have h1 : (fun ω (t : I) => noiseVec ξ t ω) =
      Gm ∘ fun ω (p : I') => ξ (torusTimeSiteIndicator (p.1.2 : ℝ) p.1.1) ω := rfl
  have h2 : (fun γ : Wiener.WienerPath (TorusSite L) => I.restrict fun t => γ t) =
      Gm ∘ fun (γ : Wiener.WienerPath (TorusSite L)) (p : I') => γ p.1.2 p.1.1 := by
    funext γ t
    rfl
  rw [h1, h2, ← AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hV,
    ← Measure.map_map hGm hVW, whiteNoise_fdd_eq_wiener hsol.noise I']

/-- The driver has the Wiener law. -/
theorem map_driverPath (hsol : IsTorusLangevinSolution L m g μ ξ φ P) [IsProbabilityMeasure P] :
    P.map (driverPath m g φ) = Wiener.wienerMeasure (TorusSite L) := by
  have hB := aemeasurable_driverPath hsol
  refine wienerPath_measure_ext fun I => ?_
  have hR : Measurable (fun γ : Wiener.WienerPath (TorusSite L) => I.restrict fun t => γ t) :=
    Finset.measurable_restrict _ |>.comp
      (measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable)
  rw [AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hB]
  exact driverPath_fdd hsol I

/-- The driver is independent of the initial field. -/
theorem indepFun_driverPath (hsol : IsTorusLangevinSolution L m g μ ξ φ P)
    [IsProbabilityMeasure P] :
    IndepFun (fun ω => WithLp.toLp 2 (φ 0 ω)) (driverPath m g φ) P := by
  classical
  have hX : AEMeasurable (fun ω => WithLp.toLp 2 (φ 0 ω)) P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hsol.initial_law.aemeasurable
  have hB := aemeasurable_driverPath hsol
  refine IndepFun.congr ?_ hX.ae_eq_mk.symm hB.ae_eq_mk.symm
  set X' := hX.mk
  set B' := hB.mk
  have hX'm : Measurable X' := hX.measurable_mk
  have hB'm : Measurable B' := hB.measurable_mk
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s c hs hc
  have hSm : MeasurableSet (X' ⁻¹' s) := hX'm hs
  -- the measures `C ↦ P(X' ∈ s, B' ∈ C)` and `P(X' ∈ s) P(B' ∈ C)` agree
  have : IsFiniteMeasure (P (X' ⁻¹' s) • P.map B') := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  have key : (P.restrict (X' ⁻¹' s)).map B' = P (X' ⁻¹' s) • P.map B' := by
    refine wienerPath_measure_ext fun I => ?_
    have hR : Measurable (fun γ : Wiener.WienerPath (TorusSite L) => I.restrict fun t => γ t) :=
      Finset.measurable_restrict _ |>.comp
        (measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable)
    have hae : ((fun γ : Wiener.WienerPath (TorusSite L) => I.restrict fun t => γ t) ∘ B')
        =ᵐ[P] fun ω => noiseCoordVec L I (noiseLpCoordinates (torusNoiseIntensity L) ξ ω) := by
      filter_upwards [hB.ae_eq_mk, ae_all_iff.2 fun t : I => driverPath_eval_ae hsol t.1]
        with ω h1 h2
      have h1' : B' ω = driverPath m g φ ω := h1.symm
      funext t
      simp only [Function.comp_apply, Finset.restrict, h1']
      exact h2 t
    have hind : IndepFun X'
        (fun ω => noiseCoordVec L I (noiseLpCoordinates (torusNoiseIntensity L) ξ ω)) P :=
      ((hsol.indep.comp (PiLp.continuous_toLp 2 _).measurable (measurable_noiseCoordVec I)).congr
        hX.ae_eq_mk (by rfl))
    have hVm : AEMeasurable
        (fun ω => noiseCoordVec L I (noiseLpCoordinates (torusNoiseIntensity L) ξ ω)) P :=
      AEMeasurable.of_eval fun t : I => aemeasurable_noiseVec hsol.noise t.1
    rw [Measure.map_map hR hB'm, Measure.map_smul, Measure.map_map hR hB'm,
      Measure.map_congr (ae_restrict_of_ae hae), Measure.map_congr hae]
    ext D hD
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hVm.restrict hD,
      Measure.map_apply_of_aemeasurable hVm hD, Measure.restrict_apply' hSm, inter_comm]
    · exact (indepFun_iff_measure_inter_preimage_eq_mul.1 hind) s D hs hD
    · exact hR.aemeasurable
  have := congrArg (fun ν : Measure (Wiener.WienerPath (TorusSite L)) => ν c) key
  simp only [Measure.map_apply hB'm hc, Measure.restrict_apply (hB'm hc), Measure.smul_apply,
    smul_eq_mul] at this
  rw [inter_comm, this]

/-- **The law of the initial field and of the driver**: `μ ⊗ W`. -/
theorem map_initial_driverPath (hsol : IsTorusLangevinSolution L m g μ ξ φ P)
    [IsProbabilityMeasure P] :
    P.map (fun ω => (WithLp.toLp 2 (φ 0 ω), driverPath m g φ ω)) =
      (μ.map (WithLp.toLp 2)).prod (Wiener.wienerMeasure (TorusSite L)) := by
  have hX : AEMeasurable (fun ω => WithLp.toLp 2 (φ 0 ω)) P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hsol.initial_law.aemeasurable
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX (aemeasurable_driverPath hsol)).1
    (indepFun_driverPath hsol), map_driverPath hsol,
    show (fun ω => WithLp.toLp 2 (φ 0 ω)) = WithLp.toLp 2 ∘ φ 0 from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (PiLp.continuous_toLp 2 _).measurable.aemeasurable
      hsol.initial_law.aemeasurable, hsol.initial_law.map_eq]

end Phi44.Proofs.TorusRev
