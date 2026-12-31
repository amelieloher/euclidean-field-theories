module

public import KPZ.Statements.Weak.Lemmas.Expansion
import KPZ.Proofs.Sec06.Expansion
import KPZ.Proofs.Closed.SampledFunctionExpansion
import KPZ.Proofs.Closed.SmoothedCovarianceFirstOrder
import KPZ.Proofs.Closed.SmoothedCovarianceExpansion

/-!
# Paper 1, Proposition 6.6 and Lemmas 6.11–6.13, from Theorem 6.4 and Lemmas 6.8–6.10 of the original paper

Each statement is the instance of the original paper's statement described in
`KPZ/Statements/Weak/Lemmas/Expansion.lean`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ.Weak

private theorem densityShape_free (ℓ : ℕ) (s : ℝ) (i : Fin (densityShape ℓ).positions) :
    observationFreeLaw (s - 1) ((densityShape ℓ).group i) = heatLaw s := by
  have hi : (i : ℕ) < (densityShape ℓ).initial := i.isLt
  simp only [ObservationShape.group, hi, observationFreeLaw, heatLaw, ↓reduceIte,
    add_sub_cancel]

/-- **Proposition 6.6 of paper 1** (`KPZ.Weak.ProductsOfDensities.Stmt`), the instance of
Theorem 6.4 for the shape `densityShape ℓ` at `T = s - 1`. -/
public theorem productsOfDensities : ProductsOfDensities.Stmt := by
  intro η k n
  obtain ⟨u₀, θ, C, hu₀, hθ, hC, H⟩ := observationExpansion η k n
  refine ⟨u₀, θ, C, hu₀, hθ, hC, fun ℓ hℓ => ?_⟩
  obtain ⟨A, B, -, hlaw, hcoef, hexp⟩ := H (densityShape ℓ) (by
    change ℓ + 0 + 0 + 0 + 0 + 0 ≤ n
    simpa using hℓ)
  have hT {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) : s - 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun d l s => A d l (s - 1), fun s => B (s - 1), ?_, ?_, ?_⟩
  · intro s hs l hl d hd hd1
    obtain ⟨hG, h0, hc⟩ := hlaw (s - 1) (hT hs) l hl d hd hd1
    refine ⟨hG, fun f hf hper hb => ?_, fun j hj f hf J hJ hcard => ?_⟩
    · refine (h0 f hf hper hb).trans ?_
      have hpi : (fun i : Fin (densityShape ℓ).positions =>
          observationFreeLaw (s - 1) ((densityShape ℓ).group i)) = fun _ => heatLaw s :=
        funext (densityShape_free ℓ s)
      unfold observationFreeIntegral
      rw [hpi]
      change (0 : ℝ) ^ 0 * (0 : ℝ) ^ 0 * _ = _
      rw [pow_zero, one_mul, one_mul]
      rfl
    · refine hc j hj f hf J (fun i hi => ?_) (Or.inl ?_)
      · rw [densityShape_free]
        exact hJ i hi
      · change 2 * j < J.card + 0 + 0
        omega
  · intro s hs d hd hd1 l hl hlt
    exact hcoef (s - 1) (hT hs) d hd hd1 l hl hlt
  · intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ s hs
    exact hexp Ω P l ξ hξ hl hlt d v hw μ hμ (s - 1) (hT hs)

private theorem integral_prod_empty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (ν : ι → Measure Plane) (φ : ι → Plane → ℝ) :
    ∫ X, (∏ i, φ i (X i)) ∂Measure.pi ν = 1 := by
  rw [Measure.pi_of_empty]
  simp

/-- **Lemma 6.11 of paper 1** (`KPZ.Weak.FunctionsOfIntegrals.Stmt`), the instance of the original paper's
Lemma 6.8 without positions. -/
public theorem functionsOfIntegrals : FunctionsOfIntegrals.Stmt := by
  intro η k n
  obtain ⟨u₀, C, hu₀, hC, H⟩ := sampledFunctionExpansion η k n
  refine ⟨u₀, C, hu₀, hC, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ T hT U hU r₁ r₂ hr index f hf Υ Q hΥ
  let a : ObservationShape := ⟨0, 0, 0, 0, r₁, r₂⟩
  have : IsEmpty (Fin a.positions) := ⟨fun i => (show Fin 0 from i).elim0⟩
  let φ : Fin a.positions → Plane → ℝ := fun i => isEmptyElim i
  have h := H Ω P l ξ hξ hl hlt d v hw μ hμ T hT U hU a (by
    change 0 + 0 + 0 + 0 + r₁ + r₂ ≤ n
    simpa using hr) n le_rfl index φ (fun i => isEmptyElim i) f hf Υ Q hΥ
  intro Pz Z Y₁ Y₂ hmem hmom hdeg hcoef happrox err
  obtain ⟨h1, h2⟩ := h hmem hmom hdeg hcoef happrox
  have hsample (z : Height × (Ω × Ω)) :
      observationSampleIntegral η d v ξ T a (fun X => ∏ i, φ i (X i)) z = Y₁ z ^ r₁ * Y₂ z ^ r₂ := by
    unfold observationSampleIntegral
    rw [integral_prod_empty, mul_one]
  have herr : (fun z => (Υ (Z z) - MvPolynomial.eval (Z z) Q) *
      observationSampleIntegral η d v ξ T a (fun X => ∏ i, φ i (X i)) z) = err := by
    funext z
    rw [hsample]
  rw [herr] at h1 h2
  exact ⟨h1, h2⟩

/-- **Lemma 6.12 of paper 1** (`KPZ.Weak.FirstOrder.Stmt`): Lemma 6.9 of the original paper at `t = 1`. -/
public theorem firstOrder : FirstOrder.Stmt := by
  intro η Ω _ P _ l ξ hξ hl hlt d hd hd1 y μ hμ
  exact smoothedCovarianceFirstOrder η Ω P l ξ hξ hl hlt d hd hd1 1 ⟨zero_le_one, le_rfl⟩ y μ hμ

/-- **Lemma 6.13 of paper 1** (`KPZ.Weak.CovarianceAtOneDistance.Stmt`): Lemma 6.10 of the original paper at
`t = 1`, with the exponent `α` and the constant `C` merged into `max C α`. -/
public theorem covarianceAtOneDistance : CovarianceAtOneDistance.Stmt := by
  intro η k hk
  obtain ⟨u₀, θ, α, C, hu₀, hθ, hα, hC, A, B, hM, hFirst, hDecay, hRem⟩ :=
    smoothedCovarianceExpansion η k hk
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hϱ (l : ℝ≥0∞) (y : Plane) : 1 ≤ 1 + torusNorm l y :=
    le_add_of_nonneg_right Metric.infDist_nonneg
  have hpow (l : ℝ≥0∞) (y : Plane) {e : ℝ} (he : 0 ≤ e) :
      C * (1 + torusNorm l y) ^ α * e ≤ max C α * (1 + torusNorm l y) ^ max C α * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le (hϱ l y) (le_max_right _ _))
      (Real.rpow_nonneg (zero_le_one.trans (hϱ l y)) _) (hC.le.trans (le_max_left _ _))) he
  refine ⟨u₀, θ, max C α, hu₀, hθ, lt_max_of_lt_left hC, fun d l j y => A d l j (1, y),
    fun j y => B j (1, y), ?_, ?_, ?_, ?_⟩
  · intro j hj hjk
    obtain ⟨hB, hA⟩ := hM j hj hjk
    exact ⟨hB.comp (measurable_const.prodMk measurable_id),
      fun d l => (hA d l).comp (measurable_const.prodMk measurable_id)⟩
  · intro d hd hd1 l hl hlt y
    obtain ⟨hK1, hK⟩ := hFirst 1 h1 d hd hd1 l hl hlt y
    refine ⟨hK1, fun j hj hjk => (hK j hj hjk).trans (hpow l y ?_)⟩
    exact add_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · intro q hq
    obtain ⟨Cq, hCq, h⟩ := hDecay q hq
    exact ⟨Cq, hCq, fun j hj hjk y => h j hj hjk 1 h1 y⟩
  · intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ y u hu
    have hu0 : 0 ≤ u := hw.coupling_pos.le
    have hlog : u * Real.log (1 + torusNorm l y) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hu0) hu
      exact Real.log_le_log (by linarith [hϱ l y]) (by linarith)
    exact ((hRem Ω P l ξ hξ hl hlt d v hw μ hμ).2.2 1 h1 y hlog).trans
      (hpow l y (pow_nonneg hu0 _))

end KPZ.Weak
