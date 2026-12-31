module

public import KPZ.Proofs.Foundations.Flow.Weak.ConditionalStep
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import KPZ.Proofs.Foundations.Flow.Weak.UniformStep
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Weak.Correlation
import KPZ.Proofs.Foundations.Flow.Weak.Sliding
import KPZ.Proofs.Foundations.Flow.Primitive
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Short-increment averages for the noise-corrected flow

Subtract the noise from the starting time. The resulting increments agree
almost surely with the one-step remainders. Averaging the errors over time
controls overlaps of neighboring strips by their total width.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

/-- The flow with the noise from the initial time removed at a fixed point. -/
@[expose] public noncomputable def flowWeakCorrected (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) (h : Height) (x : Plane) (p : ℝ × Ω) : ℝ :=
  flow η d v ξ s (max p.1 s) h p.2 x - noiseField η d v ξ s (max p.1 s) x p.2

/-- The spatial drift at a fixed point along the clamped flow. -/
@[expose] public noncomputable def flowWeakDriftAt (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) (h : Height) (x : Plane) (p : ℝ × Ω) : ℝ :=
  flowWeakDrift (pairPotential η d v 0) (flow η d v ξ s (max p.1 s) h p.2, x)

public theorem flowWeak_measurable_corrected (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : Measurable (Function.uncurry ξ)) (s : ℝ) (h : Height) (x : Plane) :
    Measurable (flowWeakCorrected η d v ξ s h x) := by
  have hc := flowWeak_measurable_clamped_flow (ξ := ξ) η hd hv hdl hξ s
  have hn := flowWeak_measurable_noise_from (ξ := ξ) η hd hv ((ENNReal.ofReal_pos.mpr hd).trans_le hdl)
    hξ s x
  have hm₁ : Measurable (fun p : ℝ × Ω => ((p.1, h), p.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hm₂ : Measurable (fun p : ℝ × Ω => (max p.1 s, p.2)) :=
    (measurable_fst.max measurable_const).prodMk measurable_snd
  have he : Measurable (fun u : Height => u x) := ContinuousMap.measurable_eval x
  have hH : Measurable (fun p : ℝ × Ω => flow η d v ξ s (max p.1 s) h p.2 x) :=
    he.comp (hc.comp hm₁)
  have hN := hn.comp hm₂
  simp only [Function.comp_def] at hN
  unfold flowWeakCorrected
  exact hH.sub hN

public theorem flowWeak_measurable_driftAt (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : Measurable (Function.uncurry ξ)) (s : ℝ) (h : Height) (x : Plane) :
    Measurable (flowWeakDriftAt η d v ξ s h x) := by
  have hc := flowWeak_measurable_clamped_flow (ξ := ξ) η hd hv hdl hξ s
  exact (flowWeak_measurable_drift _).comp
    ((hc.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).prodMk measurable_const)

private theorem noise_add_time (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s q t : ℝ} (hsq : s ≤ q) (hqt : q ≤ t) (x : Plane) :
    ∀ᵐ ω ∂P, noiseField η d v ξ s t x ω - noiseField η d v ξ s q x ω =
      noiseField η d v ξ q t x ω := by
  obtain ⟨W, _, _, hW, _⟩ := noisePrimitive η d v l hd hv hdl hlt Ω P ξ hξ
  filter_upwards [hW s t (hsq.trans hqt), hW s q hsq, hW q t hqt] with ω ht hq hqt'
  rw [← ht x, ← hq x, ← hqt' x]
  ring

private theorem ae_error_eq (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s q : ℝ} (hsq : s ≤ q) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : Height) (x : Plane) :
    let F := flowWeakCorrected η d v ξ s h x
    (fun ω => F (q + τ, ω) - F (q, ω)) =ᵐ[P] fun ω =>
      flow η d v ξ s (q + τ) h ω x - flow η d v ξ s q h ω x -
        noiseField η d v ξ q (q + τ) x ω := by
  dsimp only
  have ht := le_add_of_nonneg_right (a := q) hτ
  filter_upwards [noise_add_time η hd hv hdl hlt hξ hsq ht x] with ω hω
  simp only [flowWeakCorrected, max_eq_left hsq, max_eq_left (hsq.trans ht)]
  linarith only [hω]

private theorem residual_measurable_past (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h2 : FlowBasic.Stmt)
    {s q u τ : ℝ} (hsq : s ≤ q) (hτ : 0 ≤ τ) (hu : q + τ ≤ u)
    {h : Height} (hp : IsPeriodic l h) (x : Plane) :
    let D := fun ω => flow η d v ξ s (q + τ) h ω x - flow η d v ξ s q h ω x -
      noiseField η d v ξ q (q + τ) x ω
    let E := fun ω => D ω - τ * flowWeakDrift (pairPotential η d v 0) (flow η d v ξ s q h ω, x)
    AEStronglyMeasurable[flowTimeSigma ξ s u] E P := by
  obtain ⟨Y, hYm, hY⟩ := flowWeak_adapted_height η hd hv hdl hlt hξ h2 hsq hp
  have hqt := le_add_of_nonneg_right (a := q) hτ
  obtain ⟨Z, hZm, hZ⟩ := flowWeak_adapted_height η hd hv hdl hlt hξ h2 (hsq.trans hqt) hp
  have hle₁ : flowTimeSigma ξ s q ≤ flowTimeSigma ξ s u :=
    Regional.noiseSigma_mono (fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans (hqt.trans hu)⟩, hp.2⟩)
  have hle₂ : flowTimeSigma ξ s (q + τ) ≤ flowTimeSigma ξ s u :=
    Regional.noiseSigma_mono (fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans hu⟩, hp.2⟩)
  have hle₃ : flowTimeSigma ξ q (q + τ) ≤ flowTimeSigma ξ s u :=
    Regional.noiseSigma_mono (fun _ hp => ⟨⟨hsq.trans hp.1.1, hp.1.2.trans hu⟩, hp.2⟩)
  have hn := (flowWeak_noiseField_measurable (ξ := ξ) η hd hv
    ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) q (q + τ) x).mono hle₃ le_rfl
  have heval : Measurable (fun h : Height => h x) := ContinuousMap.measurable_eval x
  have hg : Measurable[flowTimeSigma ξ s u] (fun ω => flowWeakDrift (pairPotential η d v 0) (Y ω, x)) :=
    (flowWeak_measurable_drift (pairPotential η d v 0)).comp
    ((hYm.mono hle₁ le_rfl).prodMk measurable_const)
  have hM : Measurable[flowTimeSigma ξ s u] (fun ω =>
      Z ω x - Y ω x - noiseField η d v ξ q (q + τ) x ω -
        τ * flowWeakDrift (pairPotential η d v 0) (Y ω, x)) :=
    (((heval.comp (hZm.mono hle₂ le_rfl)).sub (heval.comp (hYm.mono hle₁ le_rfl))).sub hn).sub
      (hg.const_mul τ)
  refine hM.aestronglyMeasurable.congr ?_
  filter_upwards [hZ, hY] with ω hz hy
  rw [hz, hy]

/-- Short corrected increments have a uniform second moment. The averaged residual has a
smaller second moment than the scale of the drift after dividing by the step length. -/
public theorem flowWeak_average_errors (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt)
    {s r : ℝ} (hsr : s < r) {h : Height} (hp : IsPeriodic l h) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x : Plane, ∀ q, r ≤ q → ∀ τ, 0 < τ → τ ≤ 1 →
      let f := flowWeakCorrected η d v ξ s h x
      let g := fun ω => f (q + τ, ω) - f (q, ω)
      MemLp g 2 P ∧ (∫ ω, g ω ^ 2 ∂P) ≤ M * τ ^ 2) ∧
    ∀ (x : Plane) (t : ℝ), r ≤ t → ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      let f := flowWeakCorrected η d v ξ s h x
      let b := flowWeakDriftAt η d v ξ s h x
      let E := fun p : ℝ × Ω => f (p.1 + τ, p.2) - f p - τ * b p
      let G := fun ω => ∫ q in Icc r t, E (q, ω)
      Integrable (fun ω => G ω ^ 2) P ∧
      (∫ ω, G ω ^ 2 ∂P) ≤
        (M * τ * τ ^ (3 / 2 : ℝ)) * (t - r) ^ 2 + (M * τ ^ 2) * ((t - r) * (2 * τ)) := by
  obtain ⟨M, hM, hstep⟩ := flowWeak_uniform_step η hd hv hdl hlt hξ h1 h2 hsr hp
  refine ⟨M, hM, ?_, ?_⟩
  · intro x q hrq τ hτ hτ₁
    dsimp only
    have he := ae_error_eq η hd hv hdl hlt hξ (hsr.le.trans hrq) hτ.le h x
    obtain ⟨hLp, hsq, _⟩ := (hstep q hrq x).2.2 τ hτ hτ₁
    exact ⟨hLp.ae_eq he.symm, (integral_congr_ae (he.mono fun _ he' =>
      congrArg (· ^ 2) he')).le.trans hsq⟩
  · intro x t hrt τ hτ hτ₁
    dsimp only
    let f := flowWeakCorrected η d v ξ s h x
    let b := flowWeakDriftAt η d v ξ s h x
    let E := fun p : ℝ × Ω => f (p.1 + τ, p.2) - f p - τ * b p
    let E' (q : ℝ) (ω : Ω) :=
      flow η d v ξ s (q + τ) h ω x - flow η d v ξ s q h ω x -
        noiseField η d v ξ q (q + τ) x ω -
        τ * flowWeakDrift (pairPotential η d v 0) (flow η d v ξ s q h ω, x)
    have hEm : Measurable E := by
      have hf := flowWeak_measurable_corrected η hd hv hdl hξ.measurable_uncurry s h x
      exact ((hf.comp ((measurable_fst.add_const τ).prodMk measurable_snd)).sub hf).sub
        ((flowWeak_measurable_driftAt η hd hv hdl hξ.measurable_uncurry s h x).const_mul τ)
    have he (q : ℝ) (hrq : r ≤ q) : (fun ω => E (q, ω)) =ᵐ[P] E' q := by
      have hsq := hsr.le.trans hrq
      filter_upwards [ae_error_eq η hd hv hdl hlt hξ hsq hτ.le h x] with ω hω
      dsimp only [E, E', f, b]
      rw [hω]
      simp only [flowWeakDriftAt, max_eq_left hsq]
    have hLp (q : ℝ) (hrq : r ≤ q) : MemLp (E' q) 2 P := ((hstep q hrq x).2.2 τ hτ hτ₁).2.2.1
    have hsq (q : ℝ) (hrq : r ≤ q) : (∫ ω, E' q ω ^ 2 ∂P) ≤ M * τ ^ 2 :=
      ((hstep q hrq x).2.2 τ hτ hτ₁).2.2.2.1
    have hnear (q : ℝ) (hrq : r ≤ q) : (∫ ω, E (q, ω) ^ 2 ∂P) ≤ M * τ ^ 2 :=
      (integral_congr_ae ((he q hrq).mono fun _ he' => congrArg (· ^ 2) he')).le.trans (hsq q hrq)
    have hfar (q u : ℝ) (hrq : r ≤ q) (hru : r ≤ u) (hqu : q + τ ≤ u) :
        (∫ ω, E (q, ω) * E (u, ω) ∂P) ≤ M * τ * τ ^ (3 / 2 : ℝ) := by
      obtain ⟨K, hK, hK₂, hcond⟩ := ((hstep u hru x).2.2 τ hτ hτ₁).2.2.2.2
      have hae : (fun ω => E (q, ω) * E (u, ω)) =ᵐ[P] fun ω => E' q ω * E' u ω :=
        (he q hrq).mul (he u hru)
      rw [integral_congr_ae hae]
      exact flowWeak_error_correlation (Regional.noiseSigma_le hξ.toIsWhiteNoise)
        (hLp q hrq) (hLp u hru) hK
        (residual_measurable_past η hd hv hdl hlt hξ h2 (hsr.le.trans hrq) hτ.le hqu hp x)
        hτ (hsq q hrq) hK₂ hcond
    let Q : Measure ℝ := volume.restrict (Icc r t)
    have hQ : ∀ᵐ q ∂Q, q ∈ Icc r t := ae_restrict_mem measurableSet_Icc
    have hfar' : ∀ᵐ p ∂Q.prod Q, τ < |p.1 - p.2| →
        (∫ ω, E (p.1, ω) * E (p.2, ω) ∂P) ≤ M * τ * τ ^ (3 / 2 : ℝ) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ,
        Measure.quasiMeasurePreserving_snd.ae hQ] with p hp₁ hp₂ hgap
      rcases lt_or_ge p.1 p.2 with hlt | hge
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hgap
        exact hfar _ _ hp₁.1 hp₂.1 (by linarith only [hgap])
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hgap
        simp_rw [mul_comm (E (p.1, _))]
        exact hfar _ _ hp₂.1 hp₁.1 (by linarith only [hgap])
    obtain ⟨hi, hb⟩ := flowWeak_time_average_sq r t τ hτ.le hEm
      (U := M * τ * τ ^ (3 / 2 : ℝ)) (V := M * τ ^ 2) (by positivity) (by positivity)
      (hQ.mono fun q hq => (hLp q hq.1).ae_eq (he q hq.1).symm)
      (hQ.mono fun q hq => hnear q hq.1) hfar'
    refine ⟨hi, ?_⟩
    have hm : Q.real univ = t - r := by
      change ((volume.restrict (Icc r t)) univ).toReal = _
      rw [Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hrt)]
    change (∫ ω, (∫ q, E (q, ω) ∂Q) ^ 2 ∂P) ≤ _ at hb
    exact (by rwa [hm] at hb)

end KPZ.Foundations
