module

public import KPZ.Proofs.Sec06.Futures.Marginals
public import KPZ.Proofs.Sec06.Futures.Collect
public import KPZ.Proofs.Sec06.Futures.AveragePair

/-! The averaged Taylor terms on the common stationary sample law
(the proof of Lemma 6.7). -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

private theorem integrate_futureCoefficientRow (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) {n₀ n₁ n₂ r₁ r₂ a : ℕ} (b : ℕ → ℕ → ℕ → ℝ)
    (ν : PositionMeasures (n₀+n₁+n₂+2*a))
    (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) (hf : f ∈ unitTests l (n₀+n₁+n₂)) :
    integrateSigned ν (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f) =
      (r₁.factorial : ℝ) * r₂.factorial *
        ∑ q₁ ∈ Finset.range (a+1), ∑ q₂ ∈ Finset.range (a+1),
          if h : q₁+q₂ ≤ a then b q₁ q₂ a * integrateSigned ν
            (futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h f) else 0 := by
  classical
  let g (q₁ q₂ : ℕ) (Z : Fin (n₀+n₁+n₂+2*a) → Plane) :=
    if h : q₁+q₂ ≤ a then b q₁ q₂ a *
      futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h f Z else 0
  let S := Finset.range (a+1)
  have hi (q₁ q₂ : ℕ) : ν.Integrable (g q₁ q₂) := by
    by_cases h : q₁+q₂ ≤ a
    · have hR := represented_futureProfileRow η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT
        n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h
      obtain ⟨M,hM⟩ := represented_bounded hR hf.1 ⟨1,hf.2.2⟩
      simp only [g, dite_eq_left h]
      exact (signedIntegrable_bounded ν (represented_measurable hR hf.1 ⟨1,hf.2.2⟩) hM).const_mul _
    · simp [g, h]
  change integrateSigned ν (fun Z => (r₁.factorial : ℝ) * r₂.factorial *
    ∑ q₁ ∈ S, ∑ q₂ ∈ S, g q₁ q₂ Z) = _
  unfold integrateSigned
  have he : ν.integral (fun Z => ∑ q₁ ∈ S, ∑ q₂ ∈ S, g q₁ q₂ Z) (ContinuousLinearMap.mul ℝ ℝ) =
      ∑ q₁ ∈ S, ∑ q₂ ∈ S, ν.integral (g q₁ q₂) (ContinuousLinearMap.mul ℝ ℝ) := by
    rw [VectorMeasure.integral_finsetSum S (fun q₁ _ =>
      VectorMeasure.Integrable.fun_finsetSum S (fun q₂ _ => hi q₁ q₂))]
    apply Finset.sum_congr rfl
    intro q₁ _
    exact VectorMeasure.integral_finsetSum S (fun q₂ _ => hi q₁ q₂)
  have hh := VectorMeasure.integral_fun_smul ν (ContinuousLinearMap.mul ℝ ℝ)
    ((r₁.factorial : ℝ) * r₂.factorial) (fun Z => ∑ q₁ ∈ S, ∑ q₂ ∈ S, g q₁ q₂ Z)
  simp only [smul_eq_mul] at hh
  rw [hh, he]
  congr 1
  apply Finset.sum_congr rfl
  intro q₁ _
  apply Finset.sum_congr rfl
  intro q₂ _
  by_cases h : q₁+q₂ ≤ a
  · simp only [g, dite_eq_left h]
    exact VectorMeasure.integral_fun_smul ν (ContinuousLinearMap.mul ℝ ℝ) (b q₁ q₂ a)
      (futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h f)
  · simp [g, h]

/-- At each degree, apply the stationary sample marginal identity to every
normalized row in the coefficient. -/
public theorem stationary_coefficientAverage (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ r₁ r₂ a : ℕ) (b : ℕ → ℕ → ℕ → ℝ)
    {μ : Measure Height} {v : ℝ} (hμ : IsStationaryLaw η d v l μ)
    (B : PositionMeasures (n₀+n₁+n₂+2*a)) (hB : IsStationarySampleLaw μ l (1+T) B)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h₁ : ∀ q ≤ a, ∀ f ∈ unitTests l n₁, IsPeriodicTest l (profileTrialTest η d l 1 D₁ f q T r₁) ∧
      ∀ Y, |profileTrialTest η d l 1 D₁ f q T r₁ Y| ≤ C₁)
    (h₂ : ∀ q ≤ a, ∀ f ∈ unitTests l n₂, IsPeriodicTest l (profileTrialTest η d l 1 D₂ f q T r₂) ∧
      ∀ Y, |profileTrialTest η d l 1 D₂ f q T r₂ Y| ≤ C₂)
    (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) (hf : f ∈ unitTests l (n₀+n₁+n₂)) :
    let I (q₁ q₂ : ℕ) := ∫ h, ∫ X, futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂
      (q₁+q₂) le_rfl f X ∂Measure.pi (fun _ => maximiser (1+T) h 0) ∂μ
    integrateSigned B (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f) =
      (r₁.factorial : ℝ) * r₂.factorial *
        ∑ q₁ ∈ Finset.range (a+1), ∑ q₂ ∈ Finset.range (a+1),
          if q₁+q₂ ≤ a then b q₁ q₂ a * I q₁ q₂ else 0 := by
  rw [integrate_futureCoefficientRow η hd hd₁ (zero_lt_one.trans_le hl) hlt D₁ D₂ hD₁ hD₂ hT b B f hf]
  congr 1
  apply Finset.sum_congr rfl
  intro q₁ _
  apply Finset.sum_congr rfl
  intro q₂ _
  by_cases h : q₁+q₂ ≤ a
  · simp only [dite_eq_left h, ite_eq_left h]
    exact congrArg (b q₁ q₂ a * ·) (stationary_futureProfileRow_marginal η hd hd₁ hl hlt
      D₁ D₂ hD₁ hD₂ hT n₀ n₁ n₂ q₁ q₂ r₁ r₂ a h hμ B hB hC₁ hC₂
      (h₁ _ (by omega)) (h₂ _ (by omega)) f hf)
  · simp only [dite_eq_right h, ite_eq_right h]

end KPZ.Futures

namespace KPZ.Futures

open KPZ.Trial

/-- After averaging the product of truncated trials, the only error in
collecting the Taylor coefficients is the scalar Taylor remainder. -/
public theorem futureTrialAverage_taylor (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ r₁ r₂ K : ℕ) {μ : Measure Height}
    (hμ : IsStationaryLaw η d v l μ)
    (κ : (j : ℕ) → Kernel Height (Fin j → Plane)) [∀ j, IsMarkovKernel (κ j)]
    (hκ : ∀ᵐ h ∂μ, ∀ j, κ j h = Measure.pi (fun _ => maximiser (1+T) h 0))
    (hprob : ∀ᵐ h : Height ∂μ, IsProbabilityMeasure (maximiser (1+T) h 0))
    (B : (a : ℕ) → PositionMeasures (n₀+n₁+n₂+2*a))
    (hB : ∀ a ≤ K, IsStationarySampleLaw μ l (1+T) (B a))
    (b : ℕ → ℕ → ℕ → ℝ) (hb : ∀ q r a, a ≤ K → a < q+r → b q r a = 0)
    {u E C₁ C₂ : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hE : 1 ≤ E) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hγ₁ : ∀ j < K, 0 ≤ trialStrength η d v (D₁ j) ∧ trialStrength η d v (D₁ j) ≤ u)
    (hγ₂ : ∀ j < K, 0 ≤ trialStrength η d v (D₂ j) ∧ trialStrength η d v (D₂ j) ≤ u)
    (herr : ∀ q r, q+r ≤ K →
      |(∏ j ∈ Finset.range q, trialStrength η d v (D₁ j)) *
        (∏ j ∈ Finset.range r, trialStrength η d v (D₂ j)) -
        ∑ a ∈ Finset.range (K+1), u^a * b q r a| ≤ E * u^(K+1))
    (h₁ : ∀ q ≤ K, ∀ f ∈ unitTests l n₁, IsPeriodicTest l (profileTrialTest η d l 1 D₁ f q T r₁) ∧
      ∀ Y, |profileTrialTest η d l 1 D₁ f q T r₁ Y| ≤ C₁)
    (h₂ : ∀ q ≤ K, ∀ f ∈ unitTests l n₂, IsPeriodicTest l (profileTrialTest η d l 1 D₂ f q T r₂) ∧
      ∀ Y, |profileTrialTest η d l 1 D₂ f q T r₂ Y| ≤ C₂)
    (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) (hf : f ∈ unitTests l (n₀+n₁+n₂)) :
    let G (h : Height) := ∫ Y₀, futureTrialAverage η d v l D₁ T n₁ r₁ K κ (fun Y₁ =>
      futureTrialAverage η d v l D₂ T n₂ r₂ K κ (fun Y₂ => f (joinBlocks (Y₀,Y₁,Y₂))) h) h ∂κ n₀ h
    |(r₁.factorial : ℝ) * r₂.factorial * (∫ h, G h ∂μ) -
      ∑ a ∈ Finset.range (K+1), u^a * integrateSigned (B a)
        (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f)| ≤
      (r₁.factorial : ℝ) * r₂.factorial * (((K:ℝ)+1)^2 * E * (C₁*C₂) * u^(K+1)) := by
  intro G
  let : IsProbabilityMeasure μ := hμ.1
  let S := Finset.range (K+1)
  let γ₁ j := trialStrength η d v (D₁ j)
  let γ₂ j := trialStrength η d v (D₂ j)
  let W (q r : ℕ) := (∏ j ∈ Finset.range q, γ₁ j) * (∏ j ∈ Finset.range r, γ₂ j)
  let c : ℝ := (r₁.factorial : ℝ) * r₂.factorial
  let R (q r : ℕ) :=
    futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q r r₁ r₂ (q+r) le_rfl f
  let J (q r : ℕ) (h : Height) : ℝ :=
    ∫ X, R q r X ∂Measure.pi (fun _ => maximiser (1+T) h 0)
  let I (q r : ℕ) := ∫ h, J q r h ∂μ
  have hl₀ := zero_lt_one.trans_le hl
  have hAi (q r : ℕ) (hq : q ≤ K) (hr : r ≤ K) : Integrable (J q r) μ ∧ |I q r| ≤ C₁*C₂ := by
    obtain ⟨hm, _, hb⟩ :=
      futureProfileRow_bound η hd hd₁ hl₀ hlt D₁ D₂ hD₁ hD₂ hT le_rfl hC₂ (h₁ q hq) (h₂ r hr) f hf
    let J' (h : Height) := ∫ X, R q r X ∂κ (n₀+n₁+n₂+2*(q+r)) h
    have hJ' : Measurable J' := hm.stronglyMeasurable.integral_kernel.measurable
    have he : J' =ᵐ[μ] J q r := hκ.mono fun h hh => by
      change (∫ X, R q r X ∂κ (n₀+n₁+n₂+2*(q+r)) h) = _
      rw [hh]
    have hJb (h : Height) : |J' h| ≤ C₁*C₂ := by
      have hh := norm_integral_le_of_norm_le_const
        (μ := κ (n₀+n₁+n₂+2*(q+r)) h) (f := R q r)
        (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb z))
      rwa [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hh
    refine ⟨(Trial.integrable_bounded hJ' hJb).congr he, ?_⟩
    change |∫ h, J q r h ∂μ| ≤ _
    rw [← integral_congr_ae he, ← Real.norm_eq_abs]
    have hh := norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all _ fun h => (Real.norm_eq_abs _).trans_le (hJb h))
    rwa [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hh
  have hG : (∫ h, G h ∂μ) = ∑ q ∈ S, ∑ r ∈ S, W q r * I q r := by
    have hh : G =ᵐ[μ] fun h => ∑ q ∈ S, ∑ r ∈ S, W q r * J q r h := by
      filter_upwards [hκ,hprob] with h hh hp
      exact futureTrialAverage_product η hd hd₁ hl₀ hlt D₁ D₂ hD₁ hD₂ hT
        n₀ n₁ n₂ r₁ r₂ K κ (maximiser (1+T) h 0) h hh f hf.1 hf.2.2
    rw [integral_congr_ae hh]
    have h (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ S) :
        Integrable (fun h => W q r * J q r h) μ :=
      ((hAi q r (by have := Finset.mem_range.mp hq; omega)
        (by have := Finset.mem_range.mp hr; omega)).1).const_mul _
    rw [integral_finsetSum S (fun q hq => integrable_finsetSum S (h q hq))]
    apply Finset.sum_congr rfl
    intro q hq
    rw [integral_finsetSum S (h q hq)]
    apply Finset.sum_congr rfl
    intro r _
    exact integral_const_mul _ _
  have hB' (a : ℕ) (ha : a ∈ S) :
      integrateSigned (B a) (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f) =
        c * ∑ q ∈ Finset.range (a+1), ∑ r ∈ Finset.range (a+1),
          if q+r ≤ a then b q r a * I q r else 0 := by
    have ha' : a ≤ K := by have := Finset.mem_range.mp ha; omega
    exact stationary_coefficientAverage η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT n₀ n₁ n₂ r₁ r₂ a b
      hμ (B a) (hB a ha') hC₁ hC₂ (fun q hq => h₁ q (hq.trans ha'))
      (fun q hq => h₂ q (hq.trans ha')) f hf
  change |c * (∫ h, G h ∂μ) - ∑ a ∈ S, _| ≤ _
  rw [hG, Finset.sum_congr rfl (fun a ha => congrArg (u^a * ·) (hB' a ha))]
  have hh (a : ℕ) (x : ℝ) : u^a * (c*x) = c*(u^a*x) := by ring
  simp_rw [hh, ← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_nonneg (by dsimp [c]; positivity : 0 ≤ c)]
  exact mul_le_mul_of_nonneg_left (collect_futureScalars K hu hu₁ hE γ₁ γ₂ b I
    (fun q hq r hr => (hAi q r hq hr).2) hγ₁ hγ₂ hb herr) (by dsimp [c]; positivity)

end KPZ.Futures
