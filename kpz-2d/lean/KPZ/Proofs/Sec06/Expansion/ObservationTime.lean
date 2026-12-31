module

public import KPZ.Defs.Observations
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Joint time measurability gained from the observation itself
(Step 3 of the proof of Theorem 6.4). -/

open Filter MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Foundations

private theorem measurable_pi_markov_family {A E : Type} [MeasurableSpace A] [MeasurableSpace E]
    {n : ℕ} (κ : Fin n → Kernel A E) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun z => Measure.pi (fun i => κ i z)) := by
  let C := Set.pi univ '' Set.pi univ (fun _ : Fin n => {s : Set E | MeasurableSet s})
  have hC : generateFrom C = (inferInstance : MeasurableSpace (Fin n → E)) :=
    generateFrom_eq_pi (fun _ => generateFrom_measurableSet)
      (fun _ => isCountablySpanning_measurableSet)
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hC.symm
    (IsPiSystem.pi fun _ : Fin n => isPiSystem_measurableSet)
  intro U hU
  obtain ⟨S,hS,rfl⟩ := hU
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (κ i).measurable_coe (hS i (mem_univ i))

private noncomputable def probabilityReplacement {A : Type} [MeasurableSpace A]
    (M : A → Measure Plane) (hM : Measurable M) : Kernel A Plane :=
  ⟨fun z => if M z Set.univ = 1 then M z else Measure.dirac 0, by
    classical
    exact hM.ite ((Measure.measurable_coe MeasurableSet.univ).comp hM (measurableSet_singleton 1))
      measurable_const⟩

private theorem probabilityReplacement_markov {A : Type} [MeasurableSpace A]
    (M : A → Measure Plane) (hM : Measurable M) : IsMarkovKernel (probabilityReplacement M hM) := by
  constructor
  intro z
  change IsProbabilityMeasure (if M z Set.univ = 1 then M z else Measure.dirac 0)
  split
  · rename_i h
    exact ⟨h⟩
  · infer_instance

private theorem measurable_maximiser_comp {A : Type} [MeasurableSpace A]
    {s : A → ℝ} {h : A → Height} (hs : Measurable s) (hh : Measurable h) :
    Measurable (fun p : A => maximiser (s p) (h p) 0) := by
  let ψ (p : A) : (ℝ × Height) × Plane := ((s p, h p), 0)
  have hψ : Measurable ψ := (hs.prodMk hh).prodMk measurable_const
  change Measurable ((fun p : (ℝ × Height) × Plane => maximiser p.1.1 p.1.2 p.2) ∘ ψ)
  exact maximiserMeasurable.2.1.comp hψ

private theorem measurable_observationMaximiser {Ω : Type} [MeasurableSpace Ω]
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : Measurable (Function.uncurry ξ)) (i : Fin 4) :
    Measurable (fun p : Set.Icc (0 : ℝ) 1 × (Height × (Ω × Ω)) =>
      observationMaximiser η d v ξ p.1 p.2 i) := by
  let A := Set.Icc (0 : ℝ) 1 × (Height × (Ω × Ω))
  have hT : Measurable (fun p : A => (p.1 : ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hh : Measurable (fun p : A => p.2.1) := measurable_snd.fst
  have hfold : Measurable (fun p : A => (⟨(p.1 : ℝ), p.1.2.1⟩ : Ici (0 : ℝ))) :=
    hT.subtype_mk
  have hflow := (jointTime η d v l hd hv hdl Ω ξ hξ 0).2.2
  have hflow' (w : A → Ω) (hw : Measurable w) :
      Measurable (fun p : A => flow η d v ξ 0 p.1 p.2.1 (w p)) :=
    hflow.comp ((hfold.prodMk hh).prodMk hw)
  by_cases h0 : i = 0
  · have hs : Measurable (fun p : A => 1 + (p.1 : ℝ)) := hT.const_add 1
    simpa only [observationMaximiser, ite_eq_left h0] using measurable_maximiser_comp hs hh
  by_cases h1 : i = 1
  · simpa only [observationMaximiser, ite_eq_right h0, ite_eq_left h1] using
      measurable_maximiser_comp (s := fun _ : A => 1) measurable_const hh
  by_cases h2 : i = 2
  · have h := hflow' (fun p => p.2.2.1) measurable_snd.snd.fst
    simpa only [observationMaximiser, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] using
      measurable_maximiser_comp (s := fun _ : A => 1) measurable_const h
  · have h := hflow' (fun p => p.2.2.2) measurable_snd.snd.snd
    simpa only [observationMaximiser, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] using
      measurable_maximiser_comp (s := fun _ : A => 1) measurable_const h

/-- Fixed observation tests have a jointly measurable expectation in time.
At each time the sample in the integrand is the one in `IsObservation`. -/
public theorem measurable_observationExpectation
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ Q)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    (a : ObservationShape) {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) :
    Measurable (fun T : Set.Icc (0 : ℝ) 1 =>
      ∫ z, observationSampleIntegral η d v ξ T a f z ∂observationInputLaw μ Q) := by
  classical
  let _ := hμ.1
  let _ : SFinite (observationInputLaw μ Q) := by
    unfold observationInputLaw
    infer_instance
  let I := Set.Icc (0 : ℝ) 1
  let E := Height × (Ω × Ω)
  let A := I × E
  let M (i : Fin a.positions) (z : A) :=
    observationMaximiser η d v ξ z.1 z.2 (a.group i)
  have hm (i : Fin a.positions) : Measurable (M i) :=
    measurable_observationMaximiser hd hv hdl hξ.measurable_uncurry _
  let κ (i : Fin a.positions) := probabilityReplacement (M i) (hm i)
  let _ (i : Fin a.positions) : IsMarkovKernel (κ i) :=
    probabilityReplacement_markov (M i) (hm i)
  let K : Kernel A (Fin a.positions → Plane) :=
    ⟨fun z => Measure.pi (fun i => κ i z), measurable_pi_markov_family κ⟩
  have hread : Measurable (fun z : A => ∫ X, f X ∂K z) :=
    (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable
  let w (e : Fin 2) (z : A) : ℝ :=
    smoothedHeight 1 (flow η d v ξ 0 z.1 z.2.1 (if e = 0 then z.2.2.1 else z.2.2.2)) 0 -
      smoothedHeight (1 + z.1) z.2.1 0
  have hw (e : Fin 2) : Measurable (w e) := by
    let τ (z : A) : Ici (0 : ℝ) := ⟨z.1, z.1.2.1⟩
    have hτ : Measurable τ := (measurable_subtype_coe.comp measurable_fst).subtype_mk
    let ω (z : A) := if e = 0 then z.2.2.1 else z.2.2.2
    have hω : Measurable ω := by
      by_cases he : e = 0
      · simpa only [ω, ite_eq_left he] using (measurable_snd.snd.fst : Measurable fun z : A => z.2.2.1)
      · simpa only [ω, ite_eq_right he] using (measurable_snd.snd.snd : Measurable fun z : A => z.2.2.2)
    have hflow := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).2.2
    have hflow' := hflow.comp ((hτ.prodMk measurable_snd.fst).prodMk hω)
    have hheight := maximiserMeasurable.1
    exact (hheight.comp ((measurable_const.prodMk hflow').prodMk measurable_const)).sub
      (hheight.comp ((((measurable_subtype_coe.comp measurable_fst).const_add 1).prodMk
        measurable_snd.fst).prodMk measurable_const))
  let G (z : A) := (w 0 z) ^ a.firstPower * (w 1 z) ^ a.secondPower * ∫ X, f X ∂K z
  have hG : Measurable G := (((hw 0).pow_const _).mul ((hw 1).pow_const _)).mul hread
  have ha (T : I) : (fun z : E => G (T,z)) =ᵐ[observationInputLaw μ Q]
      observationSampleIntegral η d v ξ T a f := by
    have hsupp := (flowBasic η d v l hd hv hdl hlt Ω Q ξ hξ 0 T T.2.1).2.2.1
    have hbase := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := Q.prod Q)).ae hμ.2.1
    have hw₁ := (Measure.quasiMeasurePreserving_fst (μ := Q) (ν := Q)).ae hsupp
    have hw₂ := (Measure.quasiMeasurePreserving_snd (μ := Q) (ν := Q)).ae hsupp
    have hQ₁ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := Q.prod Q)).ae hw₁
    have hQ₂ := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := Q.prod Q)).ae hw₂
    filter_upwards [hbase,hQ₁,hQ₂] with z hz h₁ h₂
    have hper (i : Fin 4) : IsProbabilityMeasure (observationMaximiser η d v ξ T z i) := by
      have hl₀ := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
      have hp (s : ℝ) (hs : 0 < s) (h : Height) (hh : IsPeriodic l h) :
          IsProbabilityMeasure (maximiser s h 0) :=
        (smoothedHeightCalculus h (KPZ.Foundations.Tools.bounded_of_periodic hl₀ hlt hh) s hs).1 0
      unfold observationMaximiser
      split
      · exact hp _ (by linarith only [T.2.1]) _ hz.1
      · split
        · exact hp _ zero_lt_one _ hz.1
        · split
          · exact hp _ zero_lt_one _ (h₁ z.1 hz.1).1
          · exact hp _ zero_lt_one _ (h₂ z.1 hz.1).1
    have hK : K (T,z) = Measure.pi (fun i => M i (T,z)) := by
      change Measure.pi (fun i => κ i (T,z)) = _
      congr 1
      funext i
      have h := (hper (a.group i)).measure_univ
      dsimp only [κ, probabilityReplacement, Kernel.coe_mk]
      simp only [M, ite_eq_left h]
    change G (T,z) = _
    rw [show G (T,z) = w 0 (T,z) ^ a.firstPower * w 1 (T,z) ^ a.secondPower *
      ∫ X, f X ∂K (T,z) from rfl, hK]
    simp only [w, observationSampleIntegral, show (1 : Fin 2) ≠ 0 by decide,
      ite_true, ite_false, M]
  have hEq : (fun T : I => ∫ z, G (T,z) ∂observationInputLaw μ Q) =
      fun T : I => ∫ z, observationSampleIntegral η d v ξ T a f z ∂observationInputLaw μ Q :=
    funext fun T => integral_congr_ae (ha T)
  rw [← hEq]
  exact hG.stronglyMeasurable.integral_prod_right'.measurable

end KPZ.Expansion
