module

public import Phi44.Proofs.P1.OU.ItoTorus
public import Phi44.Proofs.P1.OU.PiecewiseItoCharacteristic
public import Phi44.Statements.S1314.DynLimit
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joined Itô remainders for a stationary torus solution

The law of the initial state together with its recovered driver is the
product of the Gibbs law and Wiener measure. The pathwise solution map
transfers the joined bracket estimate to every torus solution.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

open TorusRev TorusRev.Wiener

variable {L : ℕ} [NeZero L]

private theorem ou_interval_integral_measurable {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ × Ω → ℝ} (hf : Measurable f) {r t : ℝ} (hrt : r ≤ t) :
    Measurable (fun ω => ∫ u in r..t, f (u, ω)) := by
  simp only [intervalIntegral.integral_of_le hrt]
  exact (hf.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc r t))).measurable

private theorem ou_torus_remainder_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X b : ℝ → Ω → ℝ × TorusE L)
    (hX : Measurable (Function.uncurry X)) (hb : Measurable (Function.uncurry b))
    {F : ℝ × TorusE L → ℝ} (hF : ContDiff ℝ 2 F)
    {r t : ℝ} (hrt : r ≤ t) :
    Measurable (ouItoRemainder ouTorusItoNoise X b F r t) := by
  let σ := ouTorusItoNoise (L := L)
  let e := EuclideanSpace.basisFun (TorusSite L) ℝ
  have hD₁ : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by decide)
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have hD₂ : Continuous (fderiv ℝ (fderiv ℝ F)) := hDF.continuous_fderiv (by decide)
  have hTimes (u : ℝ) : Measurable (fun ω => F (X u ω)) :=
    hF.continuous.measurable.comp (hX.comp (measurable_const.prodMk measurable_id))
  have hd : Continuous (fun p : (ℝ × TorusE L) × (ℝ × TorusE L) =>
      fderiv ℝ F p.1 p.2) := (hD₁.comp continuous_fst).clm_apply continuous_snd
  have hDrift : Measurable (fun z : ℝ × Ω => fderiv ℝ F (X z.1 z.2) (b z.1 z.2)) :=
    hd.measurable.comp (hX.prodMk hb)
  have hTraceC (i : TorusSite L) : Continuous (fun x =>
      fderiv ℝ (fderiv ℝ F) x (σ (e i)) (σ (e i))) :=
    (hD₂.clm_apply continuous_const).clm_apply continuous_const
  have hTrace : Measurable (fun z : ℝ × Ω => ∑ i,
      fderiv ℝ (fderiv ℝ F) (X z.1 z.2) (σ (e i)) (σ (e i))) :=
    Finset.measurable_sum _ fun i _ => (hTraceC i).measurable.comp hX
  exact (((hTimes t).sub (hTimes r)).sub (ou_interval_integral_measurable hDrift hrt)).sub
    ((ou_interval_integral_measurable hTrace hrt).const_mul _)

private theorem ou_torus_driver_increment
    (m g : ℝ) (hg : 0 ≤ g) (ω : TorusE L × WienerPath (TorusSite L))
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let Y := W13D.diffState (torusPot L m g) (contDiff_torusPot m g) (-m) (torusPot_hess m g hg)
    (v, Y v.toNNReal ω) - (u, Y u.toNNReal ω) =
      ouTorusItoNoise (ω.2 v.toNNReal - ω.2 u.toNNReal) +
        ∫ s in u..v, ouTorusItoDrift m g (Y s.toNNReal ω) := by
  intro Y
  have hYc : Continuous (fun t : ℝ => Y t.toNNReal ω) :=
    (Infra.gradientDiffusionPath (torusPot L m g) (contDiff_torusPot m g) (-m)
      (torusPot_hess m g hg) ω.1 (√2 • ω.2)).continuous.comp continuous_real_toNNReal
  let q := fun s : ℝ => -torusForce L m g (Y s.toNNReal ω)
  have hq : Continuous q := ((contDiff_torusForce m g).continuous.comp hYc).neg
  have hEq (s : ℝ) (hs : 0 ≤ s) :
      Y s.toNNReal ω = ω.1 + (√2 • ω.2 s.toNNReal - √2 • ω.2 0) +
        ∫ z in (0 : ℝ)..s, q z := by
    have h := Infra.gradientDiffusionPath_apply (torusPot L m g) (contDiff_torusPot m g) (-m)
      (torusPot_hess m g hg) ω.1 (√2 • ω.2) s.toNNReal
    rw [Real.coe_toNNReal _ hs, gradient_torusPot, sub_eq_add_neg, ← intervalIntegral.integral_neg] at h
    exact h
  have hi : IntervalIntegrable (fun s => ouTorusItoDrift m g (Y s.toNNReal ω)) volume u v :=
    (continuous_const.prodMk hq).intervalIntegrable _ _
  apply Prod.ext
  · change v - u = 0 + ContinuousLinearMap.fst ℝ ℝ (TorusE L)
      (∫ s in u..v, ouTorusItoDrift m g (Y s.toNNReal ω))
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.fst ℝ ℝ (TorusE L)) hi]
    change v - u = 0 + ∫ _s in u..v, (1 : ℝ)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, zero_add]
  · change Y v.toNNReal ω - Y u.toNNReal ω = √2 • (ω.2 v.toNNReal - ω.2 u.toNNReal) +
      ContinuousLinearMap.snd ℝ ℝ (TorusE L) (∫ s in u..v, ouTorusItoDrift m g (Y s.toNNReal ω))
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.snd ℝ ℝ (TorusE L)) hi]
    change _ = _ + ∫ s in u..v, q s
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable (μ := volume) 0 u) (hq.intervalIntegrable (μ := volume) u v)
    rw [hEq v hv, hEq u hu, ← hadd, smul_sub]
    abel

private theorem ou_torus_ito_transport {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} (Z : Ω → Ω') (hZ : P.map Z = P') (hZm : AEMeasurable Z P)
    (X b : ℝ → Ω → ℝ × TorusE L) (X' b' : ℝ → Ω' → ℝ × TorusE L)
    (hX' : Measurable (Function.uncurry X')) (hb' : Measurable (Function.uncurry b'))
    (hEq : ∀ᵐ ω ∂P, ∀ u, X' u (Z ω) = X u ω ∧ b' u (Z ω) = b u ω)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (K : ℕ) (F : ℕ → ℝ × TorusE L → ℝ)
    (hF : ∀ k, ContDiff ℝ 2 (F k)) (v : ℝ) :
    let M := fun k => ouItoRemainder ouTorusItoNoise X b (F k) (t k : ℝ) (t (k + 1))
    let M' := fun k => ouItoRemainder ouTorusItoNoise X' b' (F k) (t k : ℝ) (t (k + 1))
    let B := fun ω => ∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
      ‖ouItoNoiseVector ouTorusItoNoise (F k) (X u ω)‖ ^ 2
    let B' := fun ω => ∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
      ‖ouItoNoiseVector ouTorusItoNoise (F k) (X' u ω)‖ ^ 2
    (∫ ω, Complex.exp (((∑ k ∈ range K, M k ω : ℝ) : ℂ) * Complex.I) ∂P) =
      (∫ ω, Complex.exp (((∑ k ∈ range K, M' k ω : ℝ) : ℂ) * Complex.I) ∂P') ∧
    (∫ ω, |B ω - v| ∂P) = ∫ ω, |B' ω - v| ∂P' := by
  intro M M' B B'
  have ht' (k : ℕ) : (t k : ℝ) ≤ t (k + 1) := NNReal.coe_le_coe.mpr (ht (Nat.le_succ k))
  have hχ : Measurable (fun ω => Complex.exp (((∑ k ∈ range K, M' k ω : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      (Finset.measurable_sum _ fun k _ => ou_torus_remainder_measurable X' b' hX' hb' (hF k) (ht' k))).mul_const _)
  have hBm : Measurable (fun ω => |B' ω - v|) := by
    refine continuous_abs.measurable.comp ?_
    apply Measurable.sub_const
    refine Finset.measurable_sum _ fun k _ => ou_interval_integral_measurable
      (f := fun z : ℝ × Ω' => ‖ouItoNoiseVector ouTorusItoNoise (F k) (X' z.1 z.2)‖ ^ 2)
      ?_ (ht' k)
    have hCont : Continuous (ouItoNoiseVector ouTorusItoNoise (F k)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        ((hF k).continuous_fderiv (by decide)).clm_apply continuous_const)
    exact ((hCont.measurable.comp hX').norm.pow_const 2)
  have hM : (fun ω => Complex.exp (((∑ k ∈ range K, M' k (Z ω) : ℝ) : ℂ) * Complex.I)) =ᵐ[P]
      fun ω => Complex.exp (((∑ k ∈ range K, M k ω : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [hEq] with ω hω
    simp only [M, M', ouItoRemainder, fun u => (hω u).1, fun u => (hω u).2]
  have hB : (fun ω => |B' (Z ω) - v|) =ᵐ[P] fun ω => |B ω - v| := by
    filter_upwards [hEq] with ω hω
    simp only [B, B', fun u => (hω u).1]
  rw [← hZ, integral_map hZm hχ.aestronglyMeasurable, integral_map hZm hBm.aestronglyMeasurable]
  exact ⟨(integral_congr_ae hM).symm, (integral_congr_ae hB).symm⟩

private theorem ou_torus_joined_ito_from_wiener
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ν : Measure (TorusE L)) [IsProbabilityMeasure ν]
    (X b : ℝ → Ω → ℝ × TorusE L)
    (Z : Ω → TorusE L × WienerPath (TorusSite L))
    (hZ : P.map Z = ν.prod (wienerMeasure (TorusSite L))) (hZm : AEMeasurable Z P)
    (Y : ℝ≥0 → TorusE L × WienerPath (TorusSite L) → TorusE L)
    (b' : ℝ → TorusE L × WienerPath (TorusSite L) → ℝ × TorusE L)
    (hYc : ∀ ω, Continuous (fun u => Y u ω))
    (hYm : ∀ u, Measurable[ouWienerFiltration (E := TorusE L) (ι := TorusSite L) u] (Y u))
    (hYjoint : Measurable (Function.uncurry Y))
    (hStat : ∀ u, (ν.prod (wienerMeasure (TorusSite L))).map (Y u) = ν)
    (hb' : ∀ ω, Continuous (fun u => b' u ω))
    (hb'm : Measurable (Function.uncurry b'))
    (hBoth : ∀ᵐ ω ∂P, ∀ u, (u, Y u.toNNReal (Z ω)) = X u ω ∧ b' u (Z ω) = b u ω)
    (hPath : ∀ ω (u v : ℝ), 0 ≤ u → 0 ≤ v →
      (v, Y v.toNNReal ω) - (u, Y u.toNNReal ω) =
        ouTorusItoNoise (ω.2 v.toNNReal - ω.2 u.toNNReal) + ∫ z in u..v, b' z ω)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (K : ℕ)
    (F : ℕ → ℝ × TorusE L → ℝ) (hF : ∀ k, ContDiff ℝ 2 (F k))
    (hD : ∀ k ∈ range K, ∃ D : TorusE L → ℝ, Integrable D ν ∧
        ∀ u ∈ Icc (t k : ℝ) (t (k + 1)), ∀ᵐ x ∂ν,
          ‖ouItoNoiseVector ouTorusItoNoise (F k) (u, x)‖ ^ 2 ≤ D x)
    {v : ℝ} (hv : 0 ≤ v) :
    let M := fun k => ouItoRemainder ouTorusItoNoise X b (F k) (t k : ℝ) (t (k + 1))
    let B := fun ω => ∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
      ‖ouItoNoiseVector ouTorusItoNoise (F k) (X u ω)‖ ^ 2
    ‖(∫ ω, Complex.exp (((∑ k ∈ range K, M k ω : ℝ) : ℂ) * Complex.I) ∂P) -
      (Real.exp (-v / 2) : ℂ)‖ ≤
      (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) * ∫ ω, |B ω - v| ∂P := by
  intro M B
  let X' := fun (u : ℝ) ω => (u, Y u.toNNReal ω)
  have h := ou_ito_piecewise_wiener_characteristic ν ν t ht K ouTorusItoNoise Y b'
    hYc hYm hYjoint hStat hb' hPath F hF hD hv
  have hX' : Measurable (Function.uncurry X') := measurable_fst.prodMk
    (hYjoint.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  have he := ou_torus_ito_transport Z hZ hZm X b X' b' hX' hb'm hBoth t ht K F hF v
  let M' := fun k => ouItoRemainder ouTorusItoNoise X' b' (F k) (t k : ℝ) (t (k + 1))
  let B' := fun ω => ∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
    ‖ouItoNoiseVector ouTorusItoNoise (F k) (X' u ω)‖ ^ 2
  have hχ : (∫ ω, Complex.exp (((∑ k ∈ range K, M k ω : ℝ) : ℂ) * Complex.I) ∂P) =
      (∫ ω, Complex.exp (((∑ k ∈ range K, M' k ω : ℝ) : ℂ) * Complex.I) ∂ν.prod (wienerMeasure (TorusSite L))) := he.1
  have hBracket : (∫ ω, |B ω - v| ∂P) =
      ∫ ω, |B' ω - v| ∂ν.prod (wienerMeasure (TorusSite L)) := he.2
  rw [hχ, hBracket]
  exact h


private theorem ou_torus_wiener_model
    (hRev : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hφ : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P) :
    let ν := (torusGibbs L m g).map (WithLp.toLp 2)
    let Z := fun ω => (WithLp.toLp 2 (φ 0 ω), driverPath m g φ ω)
    AEMeasurable Z P ∧ P.map Z = ν.prod (wienerMeasure (TorusSite L)) ∧ IsProbabilityMeasure ν ∧
    ∃ Y : ℝ≥0 → TorusE L × WienerPath (TorusSite L) → TorusE L,
      (∀ ω, Continuous (fun u => Y u ω)) ∧
      (∀ u, Measurable[ouWienerFiltration (E := TorusE L) (ι := TorusSite L) u] (Y u)) ∧
      Measurable (Function.uncurry Y) ∧
      (∀ u, (ν.prod (wienerMeasure (TorusSite L))).map (Y u) = ν) ∧
      (∀ᵐ ω ∂P, ∀ u : ℝ≥0, Y u (Z ω) = WithLp.toLp 2 (φ u ω)) ∧
      ∀ ω (u v : ℝ), 0 ≤ u → 0 ≤ v →
        (v, Y v.toNNReal ω) - (u, Y u.toNNReal ω) =
          ouTorusItoNoise (ω.2 v.toNNReal - ω.2 u.toNNReal) +
            ∫ z in u..v, ouTorusItoDrift m g (Y z.toNNReal ω) := by
  intro ν Z
  let μ := torusGibbs L m g
  let Ψ := torusPot L m g
  let hΨ := contDiff_torusPot (L := L) m g
  let hess := torusPot_hess (L := L) m g hg.le
  let Y := W13D.diffState Ψ hΨ (-m) hess
  let P' := ν.prod (wienerMeasure (TorusSite L))
  have hZ : P.map Z = P' := map_initial_driverPath hφ
  have hToLp : Measurable (WithLp.toLp 2 : TorusField L → TorusE L) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hZm : AEMeasurable Z P :=
    (hToLp.comp_aemeasurable hφ.initial_law.aemeasurable).prodMk (aemeasurable_driverPath hφ)
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (torusGibbs L m g)
    rw [← hφ.initial_law.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hφ.initial_law.aemeasurable).mpr ‹_›
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hToLp.aemeasurable).mpr ‹_›
  have hEq : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, Y u (Z ω) = WithLp.toLp 2 (φ u ω) := by
    filter_upwards [hφ.continuous] with ω hω u
    exact (toLp_eq_gradientDiffusionPath hg.le hω u).symm
  have hYc (ω : TorusE L × WienerPath (TorusSite L)) : Continuous (fun u => Y u ω) :=
    (Infra.gradientDiffusionPath Ψ hΨ (-m) hess ω.1 (√2 • ω.2)).continuous
  have hYm (u : ℝ≥0) :
      Measurable[ouWienerFiltration (E := TorusE L) (ι := TorusSite L) u] (Y u) := by
    have hh := ou_wiener_measurable_past_comp (E := TorusE L) (ι := TorusSite L) u
      (W13D.measurable_diffState Ψ hΨ (-m) hess u)
    convert hh using 1
    funext ω
    exact (W13D.diffState_past Ψ hΨ (-m) hess u u le_rfl ω.1 ω.2).symm
  have hYjoint := measurable_uncurry_of_continuous_of_measurable hYc
    (W13D.measurable_diffState Ψ hΨ (-m) hess)
  have hStat (u : ℝ≥0) : P'.map (Y u) = ν := by
    have hLaw := (hRev L m g hg Ω P ξ φ hφ).1 (u : ℝ) (NNReal.coe_nonneg u)
    have hYmu := W13D.measurable_diffState Ψ hΨ (-m) hess u
    have he : Y u ∘ Z =ᵐ[P] WithLp.toLp 2 ∘ φ (u : ℝ) :=
      hEq.mono fun ω hω => hω u
    rw [← hZ, AEMeasurable.map_map_of_aemeasurable hYmu.aemeasurable hZm,
      Measure.map_congr he, ← AEMeasurable.map_map_of_aemeasurable hToLp.aemeasurable hLaw.aemeasurable,
      hLaw.map_eq]
  exact ⟨hZm, hZ, inferInstance, Y, hYc, hYm, hYjoint, hStat, hEq, ou_torus_driver_increment m g hg.le⟩

/-- The sum of the Itô remainders of finitely many smooth pieces on a
stationary torus has Gaussian characteristic-function error controlled
by the deviation of the joined bracket. -/
public theorem ou_torus_joined_ito_characteristic
    (hRev : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hφ : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (K : ℕ)
    (F : ℕ → ℝ × TorusE L → ℝ) (hF : ∀ k, ContDiff ℝ 2 (F k))
    (hD : ∀ k ∈ range K, ∃ D : TorusE L → ℝ,
      Integrable D ((torusGibbs L m g).map (WithLp.toLp 2)) ∧
        ∀ u ∈ Icc (t k : ℝ) (t (k + 1)), ∀ᵐ x ∂((torusGibbs L m g).map (WithLp.toLp 2)),
          ‖ouItoNoiseVector ouTorusItoNoise (F k) (u, x)‖ ^ 2 ≤ D x)
    {v : ℝ} (hv : 0 ≤ v) :
    let X := fun u ω => (u, WithLp.toLp 2 (φ u.toNNReal ω))
    let b := fun u ω => ouTorusItoDrift m g (X u ω).2
    let M := fun k => ouItoRemainder ouTorusItoNoise X b (F k) (t k : ℝ) (t (k + 1))
    let B := fun ω => ∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
      ‖ouItoNoiseVector ouTorusItoNoise (F k) (X u ω)‖ ^ 2
    ‖(∫ ω, Complex.exp (((∑ k ∈ range K, M k ω : ℝ) : ℂ) * Complex.I) ∂P) -
      (Real.exp (-v / 2) : ℂ)‖ ≤
      (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) * ∫ ω, |B ω - v| ∂P := by
  intro X b M B
  let ν := (torusGibbs L m g).map (WithLp.toLp 2)
  let Z := fun ω => (WithLp.toLp 2 (φ 0 ω), driverPath m g φ ω)
  obtain ⟨hZm, hZ, hν, Y, hYc, hYm, hYjoint, hStat, hEq, hPath⟩ := ou_torus_wiener_model hRev hg hφ
  let _ : IsProbabilityMeasure ν := hν
  let X' := fun (u : ℝ) ω => (u, Y u.toNNReal ω)
  let b' := fun (u : ℝ) ω => ouTorusItoDrift m g (Y u.toNNReal ω)
  have hForce : Continuous (ouTorusItoDrift (L := L) m g) :=
    continuous_const.prodMk (contDiff_torusForce m g).continuous.neg
  have hb' (ω : TorusE L × WienerPath (TorusSite L)) : Continuous (fun u => b' u ω) :=
    hForce.comp ((hYc ω).comp continuous_real_toNNReal)
  have hX' : Measurable (Function.uncurry X') := measurable_fst.prodMk
    (hYjoint.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  have hb'm : Measurable (Function.uncurry b') := hForce.measurable.comp (measurable_snd.comp hX')
  have hBoth : ∀ᵐ ω ∂P, ∀ u, X' u (Z ω) = X u ω ∧ b' u (Z ω) = b u ω :=
    hEq.mono fun ω hω u => ⟨Prod.ext rfl (hω u.toNNReal), congrArg (ouTorusItoDrift m g) (hω u.toNNReal)⟩
  exact ou_torus_joined_ito_from_wiener ν X b Z hZ hZm Y b' hYc hYm hYjoint hStat hb' hb'm hBoth
    hPath t ht K F hF hD hv

end Phi44.Proofs
