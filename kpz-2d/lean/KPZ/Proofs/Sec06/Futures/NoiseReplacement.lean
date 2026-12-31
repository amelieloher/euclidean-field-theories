module

public import KPZ.Proofs.Sec06.Futures.ErrorInputs
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The two conditional one-interval estimates imply the averaged
replacement estimate in the proof of Lemma 6.7. -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial KPZ.Foundations
open scoped ENNReal

namespace KPZ.Futures

/-- The nonnegative error sum from OneInterval at smoothing time one. -/
@[expose] public noncomputable def futureIntervalError {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω)
    (D : ℕ → ℝ) (T : ℝ) (n r K : ℕ) (h : Height) : ℝ≥0∞ :=
  ∑ c ∈ Finset.range (r + 1), ⨆ f ∈ unitTests l n,
    ‖(∫ ω, valueAlong η d v ξ (1+T) T h 0 ω ^ c / (c.factorial : ℝ) *
      ∫ X, f X ∂Measure.pi (fun _ => maximiser 1 (flow η d v ξ 0 T h ω) 0) ∂P) -
      trialIntegral η d v l 1 D T K c h f‖ₑ

private theorem probability_maximiser {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) :
    IsProbabilityMeasure (maximiser s h 0) := by
  obtain ⟨κ,hκ,he⟩ := maximiserMeasurable.2.2.2 s hs l hl hlt 0
  exact he h hh ▸ hκ.isProbabilityMeasure h

private theorem normalized_heightPower {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {Y : A → ℝ} {C : ℝ≥0∞} (r : ℕ)
    (h : (∫⁻ a, ENNReal.ofReal |Y a ^ r| ^ (2 : ℕ) ∂μ) ≤ C ^ (2 : ℕ)) :
    (∫⁻ a, ENNReal.ofReal |Y a ^ r / (r.factorial : ℝ)| ^ (2 : ℕ) ∂μ) ≤ C ^ (2 : ℕ) := by
  refine (lintegral_mono fun a => pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2).trans h
  have hh : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  rw [abs_div, abs_of_nonneg (zero_le_one.trans hh)]
  exact div_le_self (abs_nonneg _) hh

/-- The difference between the observation and the averaged pair of truncated
trials. The trials use the same Markov versions of the initial draws. -/
public theorem futureNoiseReplacement (hWeight : WeightedPositionKernelIntegral.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {η : Mollifier} {d v T : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 ≤ v) (hT : 0 ≤ T)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    (D₁ D₂ : ℕ → ℝ) (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    (n₀ n₁ n₂ r₁ r₂ K : ℕ) (κ : (j : ℕ) → Kernel Height (Fin j → Plane)) [∀ j, IsMarkovKernel (κ j)]
    (hκ : ∀ᵐ h ∂μ, ∀ j, κ j h = Measure.pi (fun _ => maximiser (1+T) h 0))
    {C δ B : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B)
    (h₁ : eLpNorm (futureIntervalError η d v ξ P D₁ T n₁ r₁ K) 2 μ ≤ ENNReal.ofReal δ)
    (h₂ : eLpNorm (futureIntervalError η d v ξ P D₂ T n₂ r₂ K) 2 μ ≤ ENNReal.ofReal δ)
    (hm₁ : (∫⁻ z, ENNReal.ofReal |valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₁| ^ (2 : ℕ)
      ∂μ.prod P) ≤ ENNReal.ofReal C ^ (2 : ℕ))
    (hm₂ : (∫⁻ z, ENNReal.ofReal |valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₂| ^ (2 : ℕ)
      ∂μ.prod P) ≤ ENNReal.ofReal C ^ (2 : ℕ))
    (hGb : ∀ h, ∀ g ∈ unitTests l n₂, |futureTrialAverage η d v l D₂ T n₂ r₂ K κ g h| ≤ B) :
    ∃ ν : PositionMeasures (n₀+n₁+n₂),
      IsObservation η d v μ P ξ T ⟨n₀,0,n₁,n₂,r₁,r₂⟩ ν ∧
      ∀ f ∈ unitTests l (n₀+n₁+n₂),
        |integrateSigned ν f -
          (r₁.factorial : ℝ) * r₂.factorial *
            ∫ h, ∫ Y₀, futureTrialAverage η d v l D₁ T n₁ r₁ K κ (fun Y₁ =>
              futureTrialAverage η d v l D₂ T n₂ r₂ K κ (fun Y₂ => f (joinBlocks (Y₀,Y₁,Y₂))) h) h
                ∂κ n₀ h ∂μ| ≤ (r₁.factorial : ℝ) * r₂.factorial * ((2*C+B)*(2*δ)) := by
  let : IsProbabilityMeasure μ := hμ.1
  let Y (z : Height × Ω) := valueAlong η d v ξ (1+T) T z.1 0 z.2
  obtain ⟨hflow,_,hper,_,_,_⟩ := flowBasic η d v l hd hv
    ((ENNReal.ofReal_le_one.mpr hd₁).trans hl) hlt Ω P ξ hξ 0 T hT
  have hY : Measurable Y := measurable_valueAlong_obs hflow
  have hW := integrable_noisePairWeight μ P (hY.pow_const r₁) (hY.pow_const r₂)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hm₁ hm₂
  obtain ⟨ν,hν⟩ := exists_observation hWeight hl hlt hd hd₁ hv hT hξ hμ n₀ n₁ n₂ r₁ r₂ hW
  obtain ⟨κ₁,hκ₁,ha₁⟩ := futureEndpointKernel hl hlt hd hd₁ hv hT hξ hμ n₁
  obtain ⟨κ₂,hκ₂,ha₂⟩ := futureEndpointKernel hl hlt hd hd₁ hv hT hξ hμ n₂
  let w (r : ℕ) (z : Height × Ω) := Y z^r / (r.factorial : ℝ)
  have hwm (r : ℕ) : Measurable (w r) := (hY.pow_const r).div_const _
  have hm₁' := normalized_heightPower r₁ hm₁
  have hm₂' := normalized_heightPower r₂ hm₂
  have hi₁ : Integrable (w r₁) (μ.prod P) := firstMoment_integrable _ (hwm _) ENNReal.ofReal_ne_top hm₁'
  have hi₂ : Integrable (w r₂) (μ.prod P) := firstMoment_integrable _ (hwm _) ENNReal.ofReal_ne_top hm₂'
  let A (r : ℕ) (h : Height) := ∫ ω, |w r (h,ω)| ∂P
  obtain ⟨hA₁, hA₁₀, hA₁b⟩ := absolute_conditionalMoment (hwm r₁) hi₁ hm₁'
  obtain ⟨hA₂, hA₂₀, hA₂b⟩ := absolute_conditionalMoment (hwm r₂) hi₂ hm₂'
  let A' (h : Height) := A r₁ h + A r₂ h
  have hAm : Measurable A' := hA₁.add hA₂
  have hAb : eLpNorm A' 2 μ ≤ ENNReal.ofReal (2*C) := by
    refine (eLpNorm_add_le (μ := μ) (f := A r₁) (g := A r₂) (p := 2) (by norm_num)).trans ?_
    exact (add_le_add hA₁b hA₂b).trans_eq (by rw [← ENNReal.ofReal_add hC.le hC.le, two_mul])
  have hA' (h : Height) : 0 ≤ A' h := add_nonneg (hA₁₀ h) (hA₂₀ h)
  have hA : (∫⁻ h, ENNReal.ofReal (A' h) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (2*C) ^ (2 : ℕ) := by
    have he (h : Height) : ENNReal.ofReal (A' h) = ‖A' h‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hA' h)]
    simp_rw [he]
    rw [secondMoment_eq_eLpNorm hAm.aestronglyMeasurable]
    exact pow_le_pow_left' hAb _
  let F (i r : ℕ) (k : Kernel (Height × Ω) (Fin i → Plane)) :=
    conditionalReadout P k (w r)
  let G (D : ℕ → ℝ) (i r : ℕ) := futureTrialAverage η d v l D T i r K κ
  let E (D : ℕ → ℝ) (i r : ℕ) (h : Height) := (futureIntervalError η d v ξ P D T i r K h).toReal + δ
  obtain ⟨hE₁m,hE₁,hE₁b⟩ := secondMoment_errorEnvelope hδ h₁
  obtain ⟨hE₂m,hE₂,hE₂b⟩ := secondMoment_errorEnvelope hδ h₂
  have herror (D : ℕ → ℝ) (i r : ℕ) (k : Kernel (Height × Ω) (Fin i → Plane))
      (hk : ∀ᵐ z ∂μ.prod P, k z = Measure.pi (fun _ : Fin i => maximiser 1 (flow η d v ξ 0 T z.1 z.2) 0))
      (hE : ∀ᵐ h ∂μ, futureIntervalError η d v ξ P D T i r K h ≤ ENNReal.ofReal (E D i r h)) :
      ∀ᵐ h ∂μ, ∀ g ∈ unitTests l i, |F i r k g h - G D i r g h| ≤ E D i r h := by
    filter_upwards [Measure.ae_ae_of_ae_prod hk,hκ,hE] with h hh hκh hEh
    intro g hg
    have he : F i r k g h = ∫ ω, Y (h,ω)^r / (r.factorial : ℝ) *
        ∫ X, g X ∂Measure.pi (fun _ => maximiser 1 (flow η d v ξ 0 T h ω) 0) ∂P := by
      apply integral_congr_ae
      filter_upwards [hh] with ω hh
      rw [hh]
    have hg' := futureTrialAverage_eq_trialIntegral η d v l D T i r K κ h hκh g
    apply (ENNReal.ofReal_le_ofReal_iff (by dsimp only [E]; positivity)).mp
    change G D i r g h = _ at hg'
    rw [← Real.enorm_eq_ofReal_abs, he, hg']
    exact (oneInterval_futureError_le ξ P D i r K h g hg).trans hEh
  have hp₀ : ∀ᵐ h : Height ∂μ, IsProbabilityMeasure (maximiser (1+T) h 0) :=
    hμ.2.1.mono fun h hh => probability_maximiser (zero_lt_one.trans_le hl) hlt (by linarith) hh.1
  have hp₁ : ∀ᵐ z ∂μ.prod P, IsProbabilityMeasure (maximiser 1 (flow η d v ξ 0 T z.1 z.2) 0) := by
    have hh := (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hμ.2.1
    have hω := (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hper
    filter_upwards [hh,hω] with z hz hω
    exact probability_maximiser (zero_lt_one.trans_le hl) hlt one_pos (hω z.1 hz.1).1
  have hfact (r : ℕ) (z : Height × Ω) : (r.factorial : ℝ) * w r z = Y z^r := by
    dsimp only [w]
    field_simp
  refine ⟨ν,hν,fun f hf => ?_⟩
  obtain ⟨hiF,hval⟩ := observation_conditionalIntegral hν (κ n₀) κ₁ κ₂
    (hκ.mono fun h hh => hh n₀) ha₁ ha₂ hp₀ hp₁ (w r₁) (w r₂) (hwm _) (hwm _) hi₁ hi₂
    (hfact r₁) (hfact r₂) f hf
  have herr := futurePair_average_error (κ n₀) κ₁ κ₂ (hwm r₁) (hwm r₂) hi₁ hi₂
    (G D₁ n₁ r₁) (G D₂ n₂ r₂)
    (represented_futureTrialAverage η hd hd₁ (zero_lt_one.trans_le hl) hlt D₁ hD₁ hT n₁ r₁ K κ)
    (represented_futureTrialAverage η hd hd₁ (zero_lt_one.trans_le hl) hlt D₂ hD₂ hT n₂ r₂ K κ)
    f hf hB hAm.aemeasurable hE₁m hE₂m hA hE₁b hE₂b
    (ae_of_all _ fun h => ⟨hA' h, add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ,
      add_nonneg ENNReal.toReal_nonneg hδ.le⟩)
    (ae_of_all _ fun h => ⟨le_add_of_nonneg_right (hA₂₀ h), le_add_of_nonneg_left (hA₁₀ h)⟩)
    hGb (herror D₁ n₁ r₁ κ₁ ha₁ hE₁) (herror D₂ n₂ r₂ κ₂ ha₂ hE₂) hiF
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C),
    ← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← add_mul] at herr
  rw [hval, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r₁.factorial : ℝ) * r₂.factorial)]
  exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp herr) (by positivity)

end KPZ.Futures
