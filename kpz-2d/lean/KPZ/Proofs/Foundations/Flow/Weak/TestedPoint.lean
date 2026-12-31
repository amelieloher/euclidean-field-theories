module

public import KPZ.Proofs.Foundations.Flow.Weak.Integrated
public import Mathlib.Analysis.Calculus.Deriv.Basic
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Weak.TimeTest
import KPZ.Proofs.Foundations.Flow.Primitive
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time testing at a spatial point

Use the integrated equation with the noise increment starting at the lower
test endpoint, and transfer the time derivative to the test function.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

/-- The tested equation at one point for a deterministic initial height. -/
public theorem flowWeak_tested_point (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt)
    {s r t : ℝ} (hsr : s < r) (hrt : r ≤ t) {h : Height} (hp : IsPeriodic l h)
    (x : Plane) {ψ ψ' : ℝ → ℝ} (hψ : ∀ q, HasDerivAt ψ (ψ' q) q) (hψ' : Continuous ψ') :
    let H := fun q ω => flow η d v ξ s q h ω x
    let W := fun q ω => noiseField η d v ξ r q x ω
    let B := fun q ω => flowWeakDrift (pairPotential η d v 0) (flow η d v ξ s q h ω, x)
    ∀ᵐ ω ∂P, ψ t * H t ω =
      ψ r * H r ω + ψ t * W t ω +
        ∫ q in r..t, (ψ' q * (H q ω - W q ω) + ψ q * B q ω) := by
  dsimp only
  let G (p : ℝ × Ω) :=
    flow η d v ξ s (max p.1 s) h p.2 x - noiseField η d v ξ r p.1 x p.2
  let b := flowWeakDriftAt η d v ξ s h x
  let Q : Measure ℝ := volume.restrict (Icc r t)
  let A (q : ℝ) (ω : Ω) := ∫ p, (Iic q).indicator (fun p => b (p, ω)) p ∂Q
  have hf := flowWeak_measurable_clamped_flow η hd hv hdl hξ.measurable_uncurry s
  have hw := flowWeak_measurable_noise_from η hd hv ((ENNReal.ofReal_pos.mpr hd).trans_le hdl)
    hξ.measurable_uncurry r x
  have heval : Measurable (fun u : Height => u x) := ContinuousMap.measurable_eval x
  have hG : Measurable G :=
    (heval.comp (hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))).sub hw
  have hb := flowWeak_measurable_driftAt η hd hv hdl hξ.measurable_uncurry s h x
  have hA : Measurable (Function.uncurry A) := by
    let S : Set ((ℝ × Ω) × ℝ) := {q | q.2 ≤ q.1.1}
    have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst.fst
    have hm : Measurable (S.indicator (fun q : (ℝ × Ω) × ℝ => b (q.2, q.1.2))) :=
      (hb.comp (measurable_snd.prodMk measurable_fst.snd)).indicator hS
    have he : (S.indicator (fun q : (ℝ × Ω) × ℝ => b (q.2, q.1.2))) =
        (fun q => (Iic q.1.1).indicator (fun p => b (p, q.1.2)) q.2) := by
      funext q
      by_cases hq : q.2 ≤ q.1.1 <;> simp only [S, indicator_of_mem, indicator_of_notMem, hq,
        mem_ofPred_eq, mem_Iic, not_false_eq_true]
    rw [he] at hm
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable
  have hAeq (q : ℝ) (hq : q ∈ Icc r t) (ω : Ω) : A q ω = ∫ p in r..q, b (p, ω) := by
    have hI : Iic q ∩ Icc r t = Icc r q := by
      ext p
      exact ⟨fun hp' => ⟨hp'.2.1, hp'.1⟩, fun hp' => ⟨hp'.2, ⟨hp'.1, hp'.2.trans hq.2⟩⟩⟩
    dsimp only [A, Q]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hI,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hq.1]
  obtain ⟨W, _, _, hW, _⟩ := noisePrimitive η d v l hd hv hdl hlt Ω P ξ hξ
  have hzero : ∀ᵐ ω ∂P, noiseField η d v ξ r r x ω = 0 := by
    filter_upwards [hW r r le_rfl] with ω hw'
    exact (hw' x).symm.trans (sub_self _)
  have heq (q : ℝ) (hrq : r ≤ q) :
      ∀ᵐ ω ∂P, IntervalIntegrable (fun p => b (p, ω)) volume r q ∧
        G (q, ω) = G (r, ω) + ∫ p in r..q, b (p, ω) := by
    have hsq := hsr.le.trans hrq
    have h := flowWeak_integrated_corrected η hd hv hdl hlt hξ h1 h2 hsr hrq hp x
    filter_upwards [h, hW s q hsq, hW s r hsr.le, hW r q hrq, hzero] with ω h' hsq' hsr' hrq' hz
    refine ⟨h'.1, ?_⟩
    simp only [G, flowWeakCorrected, max_eq_left hsq, max_eq_left hsr.le] at h' ⊢
    rw [← hsq' x, ← hsr' x] at h'
    rw [← hrq' x, hz]
    linarith only [h'.2]
  have hqae : ∀ᵐ q ∂Q, q ∈ Icc r t := ae_restrict_mem measurableSet_Icc
  have hm : MeasurableSet {p : ℝ × Ω | G p = G (r, p.2) + A p.1 p.2} :=
    measurableSet_eq_fun hG
      ((hG.comp (measurable_const.prodMk measurable_snd)).add hA)
  have hswap : ∀ᵐ ω ∂P, ∀ᵐ q ∂Q, G (q, ω) = G (r, ω) + A q ω :=
    (Measure.ae_ae_comm (μ := Q) (ν := P) hm).mp <|
      hqae.mono fun q hq => (heq q hq.1).mono fun ω h' => h'.2.trans (by rw [hAeq q hq])
  filter_upwards [heq t hrt, hswap, hzero] with ω ht htime hz
  have ht' := (flowWeak_time_test (c := G (r, ω)) hrt ht.1 hψ hψ').2
  have hrep : (fun q => G (q, ω)) =ᵐ[volume.restrict (Ioc r t)]
      fun q => G (r, ω) + ∫ p in r..q, b (p, ω) := by
    have htime' := htime.mp (hqae.mono fun q hq he => he.trans (by rw [hAeq q hq]))
    exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) htime'
  have hI : (∫ q in r..t, (ψ' q * (G (r, ω) + ∫ p in r..q, b (p, ω)) + ψ q * b (q, ω))) =
      ∫ q in r..t, (ψ' q * G (q, ω) + ψ q * b (q, ω)) := by
    rw [intervalIntegral.integral_of_le hrt, intervalIntegral.integral_of_le hrt]
    exact integral_congr_ae (hrep.mono fun q hq => by dsimp only at hq ⊢; rw [hq])
  have he : ψ t * G (t, ω) - ψ r * G (r, ω) =
      ∫ q in r..t, (ψ' q * G (q, ω) + ψ q * b (q, ω)) := by
    rw [ht.2, ← hI]
    simpa only [intervalIntegral.integral_same, add_zero] using ht'
  have hrw : (∫ q in r..t, ψ' q * G (q, ω) + ψ q * b (q, ω)) =
      ∫ q in r..t, ψ' q * (flow η d v ξ s q h ω x - noiseField η d v ξ r q x ω) +
        ψ q * flowWeakDrift (pairPotential η d v 0) (flow η d v ξ s q h ω, x) := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hrt] at hq
    simp only [G, b, flowWeakDriftAt, max_eq_left (hsr.le.trans hq.1)]
  rw [hrw] at he
  simp only [G, max_eq_left hsr.le, max_eq_left (hsr.le.trans hrt), hz, sub_zero] at he
  linarith only [he]

end KPZ.Foundations
