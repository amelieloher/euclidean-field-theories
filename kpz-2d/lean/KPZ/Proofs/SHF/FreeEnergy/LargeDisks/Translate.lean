module

public import KPZ.Statements.SHF.FreeEnergy
import KPZ.Proofs.SHF.LimitProps.Invariance
import KPZ.Proofs.SHF.Transfer.Unconditional

/-!
# Corollary 1.2 of the SHF paper: translates of a reference limit point

Source: `paper-shf/sections/06-fluctuations.tex:204` (Step 1 of the proof of Corollary 1.2: "By
(T.inv) the mass of each of these disks has the law of `π e^{D^*_T(1)}`").

The proof of Corollary 1.2 needs the bounds of Theorem C(e) for disks centred anywhere. Instead of
comparing laws of masses of disks, we show that a translate `translate 0 e Z₀` of a reference
limit point is itself a reference limit point, along the same strengths and noises
(`translate_isRefLimitPoint`), with the same free energy `γ_*` (`flowFreeEnergy_translate`: both
are the limit of the same velocities `γ(v_k)`, Proposition 2.4(i)). Theorem C(e) then applies to
it directly.

* `isRandomFlow_translate`: translates of random flows are random flows;
* `tendstoInDistribution_of_map_eq`: a limit in distribution may be replaced by a variable with
  the same law;
* `measure_translate_ball`: `(translate 0 e Y)_{0,T}(B̄(0,r) × ℝ²) = Y_{0,T}(B̄(e,r) × ℝ²)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.LargeDisksProof

variable {Ω : Type} [MeasurableSpace Ω]

/-- The test moved by a translation (copied from `LimitProps/Invariance.lean`, where it is not
public). -/
noncomputable def translateTest (τ : ℝ) (e : Plane) (q : FlowTest) : FlowTest :=
  ⟨(q.1.1 + τ, q.1.2.1 + τ,
    q.1.2.2.comp (Homeomorph.subRight ((e, e) : Plane × Plane)).toCocompactMap),
    by have := q.2; dsimp only; linarith⟩

omit [MeasurableSpace Ω] in
/-- The pairings of a translated flow (copied from `LimitProps/Invariance.lean`). -/
theorem flowPairings_translate (W : Flow Ω) (τ : ℝ) (e : Plane) :
    flowPairings (translate τ e W) = fun q ω => flowPairings W (translateTest τ e q) ω := by
  funext q ω
  have hφ : Measurable fun z : Plane × Plane => (z.1 - e, z.2 - e) := by fun_prop
  rw [flowPairings, pairing, translate,
    integral_map hφ.aemeasurable (map_continuous q.1.2.2).aestronglyMeasurable]
  rfl

/-- **Translates of random flows are random flows.** -/
theorem isRandomFlow_translate {Z : Flow Ω} (hZ : IsRandomFlow Z) (τ : ℝ) (e : Plane) :
    IsRandomFlow (translate τ e Z) where
  measurable s t := (Measure.measurable_map _ (by fun_prop)).comp (hZ.measurable _ _)
  locallyFinite s t hst ω := by
    have := hZ.locallyFinite (s + τ) (t + τ) (by linarith) ω
    have h : translate τ e Z s t ω = (Z (s + τ) (t + τ) ω).map
        ((Homeomorph.subRight e).prodCongr (Homeomorph.subRight e)) := rfl
    rw [h]
    have := Measure.IsFiniteMeasureOnCompacts.map (Z (s + τ) (t + τ) ω)
      ((Homeomorph.subRight e).prodCongr (Homeomorph.subRight e))
    infer_instance

/-- **A limit in distribution may be replaced by a variable with the same law.** -/
theorem tendstoInDistribution_of_map_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {X : ∀ k, Ωk k → E}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Y' : Ω → E}
    (h : TendstoInDistribution X atTop Y Pk P) (hY' : AEMeasurable Y' P)
    (hlaw : P.map Y' = P.map Y) :
    TendstoInDistribution X atTop Y' Pk P := by
  refine ⟨h.forall_aemeasurable, hY', ?_⟩
  convert h.tendsto using 1
  exact congrArg 𝓝 (Subtype.ext hlaw)

/-- A translate of a reference limit point is a reference limit point along the same strengths
and noises. -/
theorem flowTendsto_translate {η : Mollifier} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀) {v : ℕ → ℝ} {N : NoiseSequence}
    (h : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀)
    (e : Plane) :
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P
      (translate 0 e Z₀) := by
  have hinv := (limitInvariance η Ω P Z₀ hZ₀).1 0 e
  intro n j
  have hm : AEMeasurable (fun ω i => flowPairings (translate 0 e Z₀) (j i) ω) P := by
    rw [flowPairings_translate]
    exact (h n (translateTest 0 e ∘ j)).aemeasurable_limit
  exact tendstoInDistribution_of_map_eq (h n j) hm (hinv n j)

/-- **A translate of a reference limit point is a reference limit point.** -/
theorem translate_isRefLimitPoint {η : Mollifier} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀) (e : Plane) :
    IsRefLimitPoint η P (translate 0 e Z₀) := by
  obtain ⟨hZ, v, hv, hv0, N, hN⟩ := hZ₀
  exact ⟨isRandomFlow_translate hZ 0 e, v, hv, hv0, N,
    flowTendsto_translate ⟨hZ, v, hv, hv0, N, hN⟩ hN e⟩

/-- **A translate has the same free energy `γ_*`**: both are the limit of the velocities
`γ(v_k)` along the same strengths (Proposition 2.4(i)). -/
theorem flowFreeEnergy_translate {η : Mollifier} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀) (e : Plane) :
    flowFreeEnergy P (translate 0 e Z₀) 1 = flowFreeEnergy P Z₀ 1 := by
  obtain ⟨hZ, v, hv, hv0, N, hN⟩ := hZ₀
  have h1 := (transfer_partSequence η v hv hv0 N Ω P Z₀ hZ hN).2
  have h2 := (transfer_partSequence η v hv hv0 N Ω P (translate 0 e Z₀)
    (isRandomFlow_translate hZ 0 e) (flowTendsto_translate ⟨hZ, v, hv, hv0, N, hN⟩ hN e)).2
  exact tendsto_nhds_unique h2 h1

omit [MeasurableSpace Ω] in
/-- `(translate 0 e Y)_{0,T}(B̄(0,r) × ℝ²) = Y_{0,T}(B̄(e,r) × ℝ²)`. -/
theorem measure_translate_ball (Y : Flow Ω) (e : Plane) (T r : ℝ) (ω : Ω) :
    translate 0 e Y 0 T ω (Metric.closedBall (0 : Plane) r ×ˢ Set.univ) =
      Y 0 T ω (Metric.closedBall e r ×ˢ Set.univ) := by
  simp only [translate, add_zero]
  rw [Measure.map_apply (by fun_prop) (measurableSet_closedBall.prod MeasurableSet.univ)]
  congr 1
  ext z
  simp [dist_eq_norm]

end KPZ.SHF.LargeDisksProof
