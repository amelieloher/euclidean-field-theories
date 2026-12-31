module

public import KPZ.Statements.Foundations.StationaryRemoval
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Sec08.StationaryChange
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The upper probability bound for stationary removal

The mass ratio has mean one. This follows from the
change of sampled law on the whole space and the unchanged first marginal.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- The probability of a large ratio of the two stationary masses is bounded by the
reciprocal of the threshold. This applies also to masses with a path factor. -/
public theorem stationaryRemoval_upper_tail
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    (H₀ : Ω → Height) (hH₀ : Measurable H₀) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H₀ ω))
    (hLaw : P.map (fun ω => center l (H₀ ω)) = μ)
    (hInd : Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P)
    {t b t₀ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (htwo : t₀ ≤ 2) (hb : 1 ≤ b) (y : Plane)
    {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc 0 t)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (t + b) (H₀ ω) y).prod (Measure.dirac y))
    {G : Path → ℝ≥0∞} (hG : Measurable G)
    (hfin : ∀ᵐ ω ∂P,
      pathMass η d v ξ I 0 (t + b) ν G ω ≠ 0 ∧ pathMass η d v ξ I 0 (t + b) ν G ω ≠ ⊤ ∧
      pathMass η d v ξ (I \ Icc 0 t₀) 0 (t + b) ν G ω ≠ 0 ∧
        pathMass η d v ξ (I \ Icc 0 t₀) 0 (t + b) ν G ω ≠ ⊤)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤) :
    P {ω | c ≤ pathMass η d v ξ I 0 (t + b) ν G ω /
      pathMass η d v ξ (I \ Icc 0 t₀) 0 (t + b) ν G ω} ≤ c⁻¹ := by
  let J := I \ Icc 0 t₀
  let M := pathMass η d v ξ I 0 (t + b) ν G
  let N := pathMass η d v ξ J 0 (t + b) ν G
  let L := pathSampledLaw η d v P ξ I 0 (t + b) ν G
  let L' := pathSampledLaw η d v P ξ J 0 (t + b) ν G
  have hpos : 0 < t + b := by linarith
  have hM := pathMassMeasurability η d v l hd hv hdl Ω P ξ hξ 0 (t + b) hpos I hI ν
    inferInstance G hG
  have hN := pathMassMeasurability η d v l hd hv hdl Ω P ξ hξ 0 (t + b) hpos J
    (hI.diff measurableSet_Icc) ν inferInstance G hG
  have hm : Measurable M := hM.1
  have hn : Measurable N := hN.1
  have hfst : L.map Prod.fst = P := (hM.2 (hfin.mono fun _ h => ⟨h.1, h.2.1⟩)).2.1
  have : IsProbabilityMeasure L' := (hN.2 (hfin.mono fun _ h => h.2.2)).1
  have hchange : L' univ = ∫⁻ p in univ, M p.1 / N p.1 ∂L :=
    removal_partStationaryChange η d v l hd hv hdl hlt Ω P ξ hξ μ hμ H₀ hH₀ hper
      hLaw hInd t b t₀ ht₀ ht htwo hb y I hI hsub ν inferInstance hν G hG hfin
      univ univ MeasurableSet.univ EventuallyEq.rfl
  have hr : Measurable (fun ω => M ω / N ω) := hm.div hn
  have hmap := lintegral_map (μ := L) hr
    (measurable_fst : Measurable (Prod.fst : Ω × Path → Ω))
  rw [hfst] at hmap
  rw [measure_univ, Measure.restrict_univ, ← hmap] at hchange
  change P {ω | c ≤ M ω / N ω} ≤ c⁻¹
  simpa only [← hchange, one_div] using
    (meas_ge_le_lintegral_div (μ := P) hr.aemeasurable hc hct)

end KPZ.DerivativeProof
