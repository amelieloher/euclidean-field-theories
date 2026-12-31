module

public import KPZ.Proofs.Sec06.Expansion.LongInitialPlanar
import KPZ.Proofs.Sec06.Expansion.OutputWindow
import KPZ.Proofs.Sec06.Expansion.TorusTime
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Sec06.OneStep.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Free values and time measurability pass to the plane along the
simultaneous cutoff and period limits, Steps 3 and 4 of the proof of Theorem 6.4. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Expansion

open Foundations OneStep

/-- Variation convergence implies setwise convergence. -/
public theorem variation_tendsto_eval {n : ℕ} (P : ℕ → PositionMeasures n) (B : PositionMeasures n)
    (hP : Tendsto (fun N => weightedVariation 1 (P N-B)) atTop (𝓝 0)) (S : Set (Fin n → Plane)) :
    Tendsto (fun N => P N S) atTop (𝓝 (B S)) := by
  have he : Tendsto (fun N => (weightedVariation 1 (P N-B)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
  refine ⟨N,fun m hm => ?_⟩
  rw [dist_eq_norm]
  exact ((SignedMeasure.norm_le_totalVariation (P m-B) S).trans
    (ENNReal.toReal_mono (measure_ne_top (P m-B).totalVariation _)
      (measure_mono (Set.subset_univ S)))).trans_lt (by simpa only [ordinaryVariation_mass] using hN m hm)

/-- Variation convergence controls the integral of each bounded measurable test. -/
public theorem variation_tendsto_test {n : ℕ} (P : ℕ → PositionMeasures n) (B : PositionMeasures n)
    (hP : Tendsto (fun N => weightedVariation 1 (P N-B)) atTop (𝓝 0))
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hb : ∀ X, |f X| ≤ 1) :
    Tendsto (fun N => integrateSigned (P N) f) atTop (𝓝 (integrateSigned B f)) := by
  have he : Tendsto (fun N => (weightedVariation 1 (P N-B)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
  refine ⟨N,fun m hm => ?_⟩
  rw [Real.dist_eq]
  have h := signedIntegral_bound (P m-B) (b := 1) hb
  change ENNReal.ofReal |integrateSigned (P m-B) f| ≤ weightedVariation 1 (P m-B) at h
  have h' := (ENNReal.toReal_mono (by rw [ordinaryVariation_mass]; exact measure_ne_top _ _) h)
  rw [ENNReal.toReal_ofReal (abs_nonneg _),show integrateSigned (P m-B) f =
    integrateSigned (P m) f-integrateSigned B f from VectorMeasure.integral_sub_vectorMeasure
      (signedIntegrable_bdd _ hf hb) (signedIntegrable_bdd _ hf hb)] at h'
  exact h'.trans_lt (hN m hm)

public theorem variationLimit_measurable {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : ℕ → X → PositionMeasures n) (B : X → PositionMeasures n) (S : Set (Fin n → Plane))
    (hP : ∀ N, Measurable (fun x => P N x S))
    (h : ∀ x, Tendsto (fun N => weightedVariation 1 (P N x-B x)) atTop (𝓝 0)) :
    Measurable (fun x => B x S) :=
  measurable_of_tendsto_metrizable hP (tendsto_pi_nhds.mpr fun x =>
    variation_tendsto_eval (fun N => P N x) (B x) (h x) S)

private theorem projection_diagonal_eventually {n : ℕ} (X : Fin n → Plane) :
    ∀ᶠ N in atTop, projectPositions (diagonalPeriod N) X = X := by
  have hpos (N : ℕ) : 0 < (diagonalPeriod N).toReal := by
    rw [diagonalPeriod,ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hlarge (i : Fin n) : ∀ᶠ N in atTop, 4*‖X i‖ ≤ (diagonalPeriod N).toReal := by
    have hh := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop (4*‖X i‖)
    obtain ⟨M,hM⟩ := eventually_atTop.1 hh
    exact eventually_atTop.2 ⟨M,fun N hN => by
      rw [diagonalPeriod,ENNReal.toReal_ofReal (by positivity)]
      exact hM (N+3) (by omega)⟩
  filter_upwards [eventually_all.mpr hlarge] with N hN
  funext i
  exact representative_eq_in_window (hpos N) ((le_div_iff₀ (by norm_num)).mpr
    (by simpa only [mul_comm] using hN i))

private theorem projectPositions_top_identity (n : ℕ) :
    projectPositions ⊤ (n := n) = id := by
  funext X
  funext i
  apply PiLp.ext
  intro j
  change X i j - (⊤ : ℝ≥0∞).toReal * (⌊X i j / (⊤ : ℝ≥0∞).toReal + 1/2⌋ : ℝ) = X i j
  rw [ENNReal.toReal_top,zero_mul,sub_zero]

/-- The diagonal finite-period free values converge to the plane free value. -/
public theorem observationFreeIntegral_diagonal {T : ℝ} (hT : 0 ≤ T) (a : ObservationShape)
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) (hB : ∀ X, |f X| ≤ 1) :
    Tendsto (fun N => observationFreeIntegral (diagonalPeriod N) T a f)
      atTop (𝓝 (observationFreeIntegral ⊤ T a f)) := by
  let Q := Measure.pi (fun i : Fin a.positions => observationFreeLaw T (a.group i))
  let _ (i : Fin a.positions) : IsProbabilityMeasure (observationFreeLaw T (a.group i)) := by
    change IsProbabilityMeasure (freePositionLaw (if a.group i = 0 then 1+T else 1))
    split
    · exact freePositionLaw_probability (by linarith only [hT])
    · exact freePositionLaw_probability one_pos
  let _ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hg (N : ℕ) : Measurable (f ∘ projectPositions (diagonalPeriod N)) :=
    hf.comp (torusPositionProjection_measurable _ _)
  have he : Tendsto (fun N => ∫ X, f (projectPositions (diagonalPeriod N) X) ∂Q)
      atTop (𝓝 (∫ X, f X ∂Q)) := tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun N => (hg N).aestronglyMeasurable) (integrable_const _) (fun N => ae_of_all _ fun X => by
      rw [Real.norm_eq_abs]; exact hB _) (ae_of_all _ fun X => tendsto_const_nhds.congr'
        ((projection_diagonal_eventually X).mono fun _ h => (congrArg f h).symm))
  unfold observationFreeIntegral
  rw [projectPositions_top_identity,Measure.map_id]
  refine (he.const_mul ((0:ℝ)^a.firstPower*(0:ℝ)^a.secondPower)).congr fun N => ?_
  simp only [Q]
  rw [integral_map (torusPositionProjection_measurable _ _).aemeasurable hf.aestronglyMeasurable]

/-- The plane limit of free zeroth coefficients has the required free value. -/
public theorem planeFree_of_diagonal {α : ℝ} (hα : 0 ≤ α) {T : ℝ} (hT : 0 ≤ T)
    (a : ObservationShape) (A : FiniteTorus → PositionMeasures a.positions) (B : PositionMeasures a.positions)
    (hvar : Tendsto (fun N => weightedVariation 1 (A (diagonalTorus hα N)-B)) atTop (𝓝 0))
    (hproj : ∀ p : FiniteTorus, IsProjectedMeasure p.val.2 (A p))
    (hfree : ∀ (p : FiniteTorus) f, Measurable f → IsPeriodicTest p.val.2 f → (∀ X, |f X| ≤ 1) →
      integrateSigned (A p) f = observationFreeIntegral p.val.2 T a f)
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) (hb : ∀ X, |f X| ≤ 1) :
    integrateSigned B f = observationFreeIntegral ⊤ T a f := by
  have h := variation_tendsto_test (fun N => A (diagonalTorus hα N)) B hvar hf hb
  apply tendsto_nhds_unique h
  apply (observationFreeIntegral_diagonal hT a hf hb).congr
  intro N
  let p := diagonalTorus hα N
  have hl := p.property.2.2.1
  have hlt := p.property.2.2.2
  obtain ⟨hu,he⟩ := projected_unitTest hl hlt hf hb
  have h' := hfree p (f ∘ projectPositions p.val.2) hu.1 hu.2.1 hu.2.2
  rw [he _ (hproj p)] at h'
  rw [h']
  unfold observationFreeIntegral
  have hp := torusPositionProjection_measurable p.val.2 a.positions
  rw [integral_map (torusPositionProjection_measurable (diagonalPeriod N) a.positions).aemeasurable
    hf.aestronglyMeasurable,
    integral_map hp.aemeasurable hu.1.aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun X => by
    change f (projectPositions p.val.2 X) = f (projectPositions p.val.2 (projectPositions p.val.2 X))
    exact congrArg f ((projectedPositionVariation.1 p.val.2 hl hlt a.positions).2.1 X).symm

end KPZ.Expansion
