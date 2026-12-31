module

public import KPZ.Proofs.Sec06.Futures.NoiseReplacement
public import KPZ.Proofs.Sec06.Futures.CoefficientAverage
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-! Total variation remainder of the two-future expansion (Lemma 6.7). -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial KPZ.Foundations
open scoped ENNReal

namespace KPZ.Futures

public theorem future_remainder (hWeight : WeightedPositionKernelIntegral.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {η : Mollifier} {d v T : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 ≤ v) (hT : 0 ≤ T)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    (D₁ D₂ : ℕ → ℝ) (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    (n₀ n₁ n₂ r₁ r₂ K : ℕ) {u E C C₁ C₂ δ : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hE : 1 ≤ E) (hC : 0 < C) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hδ : 0 < δ)
    (hγ₁ : ∀ j < K, 0 ≤ trialStrength η d v (D₁ j) ∧ trialStrength η d v (D₁ j) ≤ u)
    (hγ₂ : ∀ j < K, 0 ≤ trialStrength η d v (D₂ j) ∧ trialStrength η d v (D₂ j) ≤ u)
    (h₁ : ∀ q ≤ K, ∀ f ∈ unitTests l n₁, IsPeriodicTest l (profileTrialTest η d l 1 D₁ f q T r₁) ∧
      ∀ Y, |profileTrialTest η d l 1 D₁ f q T r₁ Y| ≤ C₁)
    (h₂ : ∀ q ≤ K, ∀ f ∈ unitTests l n₂, IsPeriodicTest l (profileTrialTest η d l 1 D₂ f q T r₂) ∧
      ∀ Y, |profileTrialTest η d l 1 D₂ f q T r₂ Y| ≤ C₂)
    (hi₁ : eLpNorm (futureIntervalError η d v ξ P D₁ T n₁ r₁ K) 2 μ ≤ ENNReal.ofReal δ)
    (hi₂ : eLpNorm (futureIntervalError η d v ξ P D₂ T n₂ r₂ K) 2 μ ≤ ENNReal.ofReal δ)
    (hm₁ : (∫⁻ z, ENNReal.ofReal |valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₁| ^ (2 : ℕ)
      ∂μ.prod P) ≤ ENNReal.ofReal C ^ (2 : ℕ))
    (hm₂ : (∫⁻ z, ENNReal.ofReal |valueAlong η d v ξ (1+T) T z.1 0 z.2 ^ r₂| ^ (2 : ℕ)
      ∂μ.prod P) ≤ ENNReal.ofReal C ^ (2 : ℕ))
    (b : ℕ → ℕ → ℕ → ℝ) (hb : ∀ q r a, a ≤ K → a < q+r → b q r a = 0)
    (herr : ∀ q r, q+r ≤ K →
      |(∏ j ∈ Finset.range q, trialStrength η d v (D₁ j)) *
        (∏ j ∈ Finset.range r, trialStrength η d v (D₂ j)) -
        ∑ a ∈ Finset.range (K+1), u^a * b q r a| ≤ E * u^(K+1))
    (O : (a : ℕ) → PositionMeasures (n₀+n₁+n₂+2*a) →ₗ[ℝ] PositionMeasures (n₀+n₁+n₂))
    (hO : ∀ a ν, IsProjectedMeasure l (O a ν) ∧ ∀ f ∈ unitTests l (n₀+n₁+n₂),
      integrateSigned (O a ν) f = integrateSigned ν
        (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f))
    (B : (a : ℕ) → PositionMeasures (n₀+n₁+n₂+2*a))
    (hB : ∀ a ≤ K, IsStationarySampleLaw μ l (1+T) (B a)) :
    ∃ ν : PositionMeasures (n₀+n₁+n₂), IsObservation η d v μ P ξ T ⟨n₀,0,n₁,n₂,r₁,r₂⟩ ν ∧
      weightedVariation 1 (ν - ∑ a ∈ Finset.range (K+1), u^a • O a (B a)) ≤ ENNReal.ofReal
        ((r₁.factorial : ℝ) * r₂.factorial *
          ((2*C+(1+(K:ℝ))*C₂)*(2*δ) + ((K:ℝ)+1)^2 * E * (C₁*C₂) * u^(K+1))) := by
  classical
  let : IsProbabilityMeasure μ := hμ.1
  let S := Finset.range (K+1)
  have hl₀ := zero_lt_one.trans_le hl
  have hs : 0 < (1:ℝ) + T := by linarith
  choose κ hκ hκ' using fun j => maximiserSampleKernel hl₀ hlt hs j
  let : ∀ j, IsMarkovKernel (κ j) := hκ
  have hκa : ∀ᵐ h ∂μ, ∀ j, κ j h = Measure.pi (fun _ => maximiser (1+T) h 0) :=
    hμ.2.1.mono fun h hh j => hκ' j h hh.1
  have hM : ∀ᵐ h : Height ∂μ, IsProbabilityMeasure (maximiser (1+T) h 0) := by
    obtain ⟨k,hk,hk'⟩ := maximiserMeasurable.2.2.2 (1+T) hs l hl₀ hlt 0
    exact hμ.2.1.mono fun h hh => hk' h hh.1 ▸ hk.isProbabilityMeasure h
  have hG (h : Height) (g : (Fin n₂ → Plane) → ℝ) (hg : g ∈ unitTests l n₂) :
      |futureTrialAverage η d v l D₂ T n₂ r₂ K κ g h| ≤ (1+(K:ℝ))*C₂ :=
    futureTrialAverage_abs η d v l D₂ T n₂ r₂ K κ
      (fun j hj => ⟨(hγ₂ j hj).1,(hγ₂ j hj).2.trans hu₁⟩) g (fun q hq => (h₂ q hq g hg).2) h
  obtain ⟨ν,hν,herrN⟩ := futureNoiseReplacement hWeight hl hlt hd hd₁ hv hT hξ hμ
    D₁ D₂ hD₁ hD₂ n₀ n₁ n₂ r₁ r₂ K κ hκa hC hδ
    (by positivity : 0 < (1+(K:ℝ))*C₂) hi₁ hi₂ hm₁ hm₂ hG
  let L : PositionMeasures (n₀+n₁+n₂) := ν - ∑ a ∈ S, u^a • O a (B a)
  have hL : IsProjectedMeasure l L := by
    let π := projectPositions l (n := n₀+n₁+n₂)
    let M : PositionMeasures (n₀+n₁+n₂) →ₗ[ℝ] PositionMeasures (n₀+n₁+n₂) :=
      VectorMeasure.mapₗ π
    change M L = L
    simp only [L, map_sub, map_sum, map_smul]
    have hν' : M ν = ν := hν.1
    have hOx (a : ℕ) : M (O a (B a)) = O a (B a) := (hO a (B a)).1
    simp only [hν',hOx]
  refine ⟨ν,hν,projected_variation_bound (ENNReal.toReal_pos hl₀.ne' hlt.ne).ne' L hL ?_⟩
  intro f hf
  have hN := herrN f hf
  have hTay := futureTrialAverage_taylor η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT n₀ n₁ n₂ r₁ r₂ K
    hμ κ hκa hM B hB b hb hu hu₁ hE hC₁ hC₂ hγ₁ hγ₂ herr h₁ h₂ f hf
  have he : integrateSigned L f = integrateSigned ν f -
      ∑ a ∈ S, u^a * integrateSigned (B a)
        (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f) := by
    unfold L integrateSigned
    rw [VectorMeasure.integral_sub_vectorMeasure (signedIntegrable_bounded ν hf.1 hf.2.2)
      (signedIntegrable_bounded _ hf.1 hf.2.2), VectorMeasure.integral_finsetSum_vectorMeasure
        (fun _ _ => signedIntegrable_bounded _ hf.1 hf.2.2)]
    simp only [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => congrArg (u^a * ·) ((hO a (B a)).2 f hf)
  apply ENNReal.ofReal_le_ofReal
  rw [he]
  refine (abs_sub_le _ _ _).trans ((add_le_add hN hTay).trans_eq ?_)
  ring

end KPZ.Futures
