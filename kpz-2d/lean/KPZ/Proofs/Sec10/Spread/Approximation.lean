module

public import KPZ.Proofs.Sec10.Spread.LocalMass
public import KPZ.Proofs.Sec10.Spread.Clipping
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import Mathlib.Probability.Kernel.Composition.Prod

/-! Local approximations of the centered logarithmic mass in Lemma 10.7. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Spread

open Foundations Foundations.Measurability

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

@[expose] public noncomputable def centeredMassHeight (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ)
    (t A shift : ℝ) (y : Plane) (q : Height × Ω) : ℝ :=
  (smoothedHeight 1 (flow η d v ξ 0 t q.1 q.2) y - smoothedHeight (t + 1) q.1 y - shift) / A

public theorem measurable_smooth {Ω : Type*} [MeasurableSpace Ω] {H : Ω → Height}
    (hH : Measurable H) (s : ℝ) (y : Plane) : Measurable (fun ω => smoothedHeight s (H ω) y) :=
  maximiserMeasurable.1.comp ((measurable_const.prodMk hH).prodMk measurable_const)

public theorem measurable_centeredMassHeight (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {t : ℝ} (ht : 0 ≤ t) (A shift : ℝ) (y : Plane) :
    Measurable (centeredMassHeight η d v ξ t A shift y) :=
  (((measurable_smooth (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).1 1 y).sub
    (measurable_smooth measurable_fst (t + 1) y)).sub measurable_const).div_const _

public theorem confined_approximation (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ h : Height ∂μ, IsPeriodic l h) {t : ℝ} (ht : 0 < t)
    {A L : ℝ} (hA : 1 ≤ A) (hL : 0 < L) (shift R : ℝ) (y : Plane)
    (ν : Kernel (Height × Ω) (Plane × Plane)) [IsMarkovKernel ν]
    (hν : ∀ᵐ p : Height × Ω ∂μ.prod P,
      ν p = (maximiser (t + 1) p.1 y).prod (Measure.dirac y))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (htail : sampledLaw η d v (μ.prod P) (fun f p => ξ f p.2)
      (Icc 0 t) 0 (t + 1) ν
      {q | ∃ s ∈ Icc 0 (t + 1), R < ‖q.2 s - y‖} ≤ ENNReal.ofReal δ)
    (hi : Integrable (centeredMassHeight η d v ξ t A shift y) (μ.prod P)) :
    ∃ B : Height × Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace Height).prod (noiseSigma ξ (region l d t R y))] B ∧
        ∫ p, cappedDist (centeredMassHeight η d v ξ t A shift y p) (B p) ∂μ.prod P ≤
          (∫ p, |centeredMassHeight η d v ξ t A shift y p| ∂μ.prod P) / L + 2 * δ := by
  let X := centeredMassHeight η d v ξ t A shift y
  let ξ' : NoiseSpace l → Height × Ω → ℝ := fun f p => ξ f p.2
  have hξ' : IsRegularWhiteNoise l ξ' (μ.prod P) :=
    hξ.comp_measurePreserving measurePreserving_snd
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨κ₀, hκ₀, hκ₀eq⟩ := maximiserMeasurable.2.2.2 (t + 1) (by linarith) l hl hlt y
  let κ := κ₀ ×ₖ Kernel.const Height (Measure.dirac y)
  have hκ (h : Height) (hh : IsPeriodic l h) :
      κ h = (maximiser (t + 1) h y).prod (Measure.dirac y) := by
    rw [Kernel.prod_apply, hκ₀eq h hh, Kernel.const_apply]
  obtain ⟨B, hB, hBeq⟩ := regional_restricted (η := η) (d := d) (v := v) hd hv hdl hξ ht R y κ
  let M := mass η d v ξ' (Icc 0 t) 0 (t + 1) ν
  let N := restrictedMass η d v ξ' (Icc 0 t) 0 (t + 1) ν (Metric.closedBall y R)
  have hMm : Measurable M := by
    simpa only [M, mass_eq_pathMass] using measurable_pathMass η hd hv hl
      hξ'.measurable_uncurry (I := Icc 0 t) measurableSet_Icc 0 (t + 1) ν (G := 1) measurable_one
  have hNm : Measurable N := by
    have hm := measurable_pathMass η hd hv hl hξ'.measurable_uncurry
      (I := Icc 0 t) measurableSet_Icc 0 (t + 1) ν
      (G := (confined t R y).indicator 1) (measurable_one.indicator (measurableSet_confined t R y))
    have he : N = pathMass η d v ξ' (Icc 0 t) 0 (t + 1) ν ((confined t R y).indicator 1) := by
      unfold N pathMass restrictedMass
      simp only [inter_eq_left.2 (Icc_subset_Icc_right (show t ≤ t + 1 by linarith))]
      funext ω
      congr 1
      funext z
      apply lintegral_congr
      intro Z
      change (confined t R y).indicator _ Z = _
      by_cases h : Z ∈ confined t R y
      · simp only [indicator_of_mem h, Pi.one_apply, one_mul]
      · simp only [indicator_of_notMem h, zero_mul]
    rw [he]
    exact hm
  have hBamb := hB.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
    (Regional.noiseSigma_le hξ.toIsWhiteNoise))) le_rfl
  have hmκ : Measurable (fun q : Height × Ω =>
      restrictedMass η d v ξ (Icc 0 t) 0 (t + 1) (Kernel.const Ω (κ q.1))
        (Metric.closedBall y R) q.2) := by
    let κ' : Kernel (Height × Ω) (Plane × Plane) := κ.comap Prod.fst measurable_fst
    have hm := measurable_pathMass η hd hv hl hξ'.measurable_uncurry (I := Icc 0 t)
      measurableSet_Icc 0 (t + 1) κ' (G := (confined t R y).indicator 1)
      (measurable_one.indicator (measurableSet_confined t R y))
    convert hm using 1
    funext q
    unfold restrictedMass pathMass
    simp only [κ', Kernel.comap_apply, Kernel.const_apply,
      inter_eq_left.2 (Icc_subset_Icc_right (show t ≤ t + 1 by linarith))]
    congr 1
    funext z
    apply lintegral_congr
    intro Z
    change (confined t R y).indicator _ Z = _
    by_cases h : Z ∈ confined t R y
    · simp only [indicator_of_mem h, Pi.one_apply, one_mul, ξ', weight]
    · simp only [indicator_of_notMem h, zero_mul]
  have hBN : B =ᵐ[μ.prod P] N := by
    have heq := (Measure.ae_prod_iff_ae_ae (μ := μ) (measurableSet_eq_fun hBamb hmκ)).2
      (ae_of_all μ hBeq)
    filter_upwards [heq, hν, measurePreserving_fst.quasiMeasurePreserving.ae hμ] with q hq hνq hqper
    rw [hq]
    unfold N restrictedMass
    rw [Kernel.const_apply, hκ q.1 hqper, hνq]
    rfl
  have hMH := mass_as_exp (η := η) hd hv hdl hlt hξ' ht (H := Prod.fst)
    ((measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hμ) y ν hν
  have hMpos : ∀ᵐ q ∂μ.prod P, M q ≠ 0 ∧ M q ≠ ⊤ := by
    filter_upwards [hMH] with q hq
    unfold M
    rw [hq]
    exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  let loss (q : Height × Ω) := (1 - (M q)⁻¹ * N q).toReal
  have hLossM : Measurable loss :=
    (measurable_const.sub (hMm.inv.mul hNm)).ennreal_toReal
  have hLossB : ∀ q, loss q ≤ 1 := fun q => by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top tsub_le_self
  have hLossI : Integrable loss (μ.prod P) := (integrable_const 1).mono' hLossM.aestronglyMeasurable
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hLossB q)
  have hLoss : ∫ q, loss q ∂μ.prod P ≤ δ := by
    apply (ENNReal.ofReal_le_ofReal_iff hδ).1
    rw [ofReal_integral_eq_lintegral_ofReal hLossI (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    simp_rw [loss, ENNReal.ofReal_toReal ((tsub_le_self (a := 1)).trans_lt ENNReal.one_lt_top).ne]
    exact (lostFraction hd hv hl hξ'.toIsWhiteNoise y ν hMpos).trans htail
  let V (q : Height × Ω) := clip L ((Real.log (B q).toReal - shift) / A)
  have hV : Measurable[(inferInstance : MeasurableSpace Height).prod (noiseSigma ξ (region l d t R y))] V :=
    measurable_const.max (measurable_const.min
      (((Real.measurable_log.comp hB.ennreal_toReal).sub measurable_const).div_const _))
  have hVA := hV.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
    (Regional.noiseSigma_le hξ.toIsWhiteNoise))) le_rfl
  refine ⟨V, hV, ?_⟩
  have hXm := measurable_centeredMassHeight (η := η) hd hv hdl hlt hξ ht.le A shift y
  change (∫ q, cappedDist (X q) (V q) ∂μ.prod P) ≤ _
  calc
    _ ≤ ∫ q, |X q| / L + 2 * loss q ∂μ.prod P := by
      refine integral_mono_ae (integrable_cappedDist hXm hVA)
        ((hi.abs.div_const _).add (hLossI.const_mul _)) ?_
      filter_upwards [hMH, hMpos, hBN] with q hmq ⟨h0, htop⟩ hbq
      have hle : N q ≤ M q := lintegral_mono fun z =>
        lintegral_mono (indicator_le_self _ _)
      have hXq : X q = (Real.log (M q).toReal - shift) / A := by
        unfold M
        rw [hmq, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
        rfl
      rw [hXq]
      have hVq : V q = clip L ((Real.log (N q).toReal - shift) / A) := by
        unfold V
        rw [hbq]
      rw [hVq]
      exact clipping_error hA hL h0 htop hle shift
    _ ≤ _ := by
      rw [integral_add (hi.abs.div_const _) (hLossI.const_mul _), integral_div, integral_const_mul]
      gcongr

end KPZ.Spread
