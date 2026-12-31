module

public import KPZ.Proofs.Sec06.Expansion.PolynomialData
import KPZ.Proofs.Sec06.Expansion.TorusCoefficients
import KPZ.Proofs.Sec06.Expansion.LengthChoice
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Sec05.Interval.Constants

/-! The finite-torus expansion and its free constant term for long-initial
observations, Step 3 of the proof of Theorem 6.4. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Expansion

private theorem signed_test_integrable {n : ℕ} (ν : PositionMeasures n)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hb : ∀ X, |f X| ≤ 1) : ν.Integrable f := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  exact Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hb X))

private theorem integrateSigned_sub {n : ℕ} (ν ρ : PositionMeasures n)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hb : ∀ X, |f X| ≤ 1) :
    integrateSigned (ν - ρ) f = integrateSigned ν f - integrateSigned ρ f :=
  VectorMeasure.integral_sub_vectorMeasure (signed_test_integrable ν hf hb)
    (signed_test_integrable ρ hf hb)

private theorem free_value_of_convergence {n : ℕ} (P : ℕ → PositionMeasures n)
    (B : PositionMeasures n) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (N₀ : ℕ)
    (hP : ∀ N ≥ N₀, weightedVariation 1 (P N - B) ≤ ENNReal.ofReal (C * Real.exp (-c * N)))
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hb : ∀ X, |f X| ≤ 1)
    (I : ℝ) (hI : ∀ N ≥ N₀, integrateSigned (P N) f = I) :
    integrateSigned B f = I := by
  have hlim : Tendsto (fun N : ℕ => C * Real.exp (-c * N)) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc)).const_mul C
    simpa only [Function.comp_def, mul_zero, neg_mul, mul_comm c] using hh
  have hzero : |I - integrateSigned B f| ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩)
    have h := (OneStep.signedIntegral_bound (P N - B) (b := 1) hb).trans (hP N hN)
    rw [integrateSigned_sub _ _ hf hb, hI N hN] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))).symm

private theorem polynomial_distance {n K : ℕ} {u a : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (P B : ℕ → PositionMeasures n) (h : ∀ j ≤ K,
      weightedVariation 1 (P j - B j) ≤ ENNReal.ofReal a) :
    weightedVariation 1 (expansionPolynomial K u P - expansionPolynomial K u B) ≤
      ENNReal.ofReal ((K + 1) * a) := by
  rw [expansionPolynomial, expansionPolynomial, ← Finset.sum_sub_distrib]
  refine (weightedVariation_sum 1 _ _).trans ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal a) (fun j hj => ?_)).trans_eq ?_)
  · rw [← smul_sub (u ^ j) (P j) (B j), weightedVariation_smul, abs_of_nonneg (pow_nonneg hu _)]
    exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (pow_le_one₀ hu hu₁))
      (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans_eq (one_mul _)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (K + 1))]
    push_cast
    rfl

/-- Long-initial observations have a torus expansion with uniformly bounded
projected coefficients and the correct zeroth-order value. -/
public theorem torusObservationExpansion (η : Mollifier) (k n : ℕ) :
    ∃ (ū C c₁ A : ℝ) (N₀ : ℕ) (αs : ℕ → ℕ → ℝ) (αo : ℕ → ℕ → ℕ → ℝ),
    0 < ū ∧ 0 < C ∧ 0 < c₁ ∧ 1 ≤ A ∧ 1 ≤ N₀ ∧
    (∀ m, 3 ≤ αs m 0 ∧ StrictMono (αs m)) ∧ (∀ m r, 3 ≤ αo m r 0 ∧ StrictMono (αo m r)) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ n₀ n₁ n₂ r₁ r₂ : ℕ,
    let a : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
    a.size ≤ n →
    ∃ (P : ℕ → ℕ → PositionMeasures a.positions) (B : ℕ → PositionMeasures a.positions),
      (∀ N ≥ 1, Nonempty (PolynomialData η (k+1) n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ (P N))) ∧
      (∀ j ≤ k, ∀ N ≥ N₀, weightedVariation 1 (P N j - B j) ≤ ENNReal.ofReal (C * Real.exp (-c₁ * N))) ∧
      (∀ j ≤ k, IsProjectedMeasure l (B j) ∧ weightedVariation 1 (B j) ≤ ENNReal.ofReal C) ∧
      (∀ f : (Fin a.positions → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
        (∀ X, |f X| ≤ 1) → integrateSigned (B 0) f = observationFreeIntegral l T a f) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ Q →
        ∀ v, WeakCoupling η ū d v → ∀ μ, IsStationaryLaw η d v l μ →
          ∃ ν : PositionMeasures a.positions, IsObservation η d v μ Q ξ T a ν ∧
            ExpansionError (weightedVariation 1) k C (referenceCoupling η d v) ν B := by
  let K := k + 1
  obtain ⟨c₀,u₀,c,D,C,c₁,hc₀,hu₀,hc,hD,hC,hc₁,N₀,A,αs,αo,hN₀,hA,hαs,hαo,h⟩ := torusCoefficientLimits η K n
  obtain ⟨ū,hū,hū₀,hū₁,hlen⟩ := logarithmic_length K N₀ hc₀ hu₀ hc hc₁ hD.le
  let C' := 2 * D + ((K : ℝ) + 2) * C
  have hC' : C ≤ C' := by
    dsimp only [C']
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hC.le, hD.le, hC.le]
  refine ⟨ū,C',c₁,A,N₀,αs,αo,hū,hC.trans_le hC',hc₁,hA,hN₀,hαs,hαo,?_⟩
  intro d hd hd₁ l hl hlt T hT n₀ n₁ n₂ r₁ r₂ a ha
  obtain ⟨P,B,hdata,hB,hfree,hobs⟩ := h d hd hd₁ l hl hlt T hT n₀ n₁ n₂ r₁ r₂ ha
  refine ⟨P,B,hdata,?_,?_,?_,?_⟩
  · intro j hj N hN
    exact ((hB j (by omega)).2.2 N hN).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le))
  · intro j hj
    have h := hB j (by omega)
    exact ⟨h.1,h.2.1.trans (ENNReal.ofReal_le_ofReal hC')⟩
  · intro f hf hp hb
    exact free_value_of_convergence (fun N => P N 0) (B 0) c₁ C hc₁ hC.le N₀
      (hB 0 (Nat.zero_le _)).2.2 hf hb _ (fun N hN => hfree N hN f hf hp hb)
  intro Ω _ Q _ ξ hξ v hw μ hμ
  let u := referenceCoupling η d v
  have hu : 0 < u := hw.coupling_pos
  have hu₁ : u ≤ 1 := hw.coupling_le.trans hū₁
  obtain ⟨N,hN,hN',hNrate,he⟩ := hlen u ⟨hu,hw.coupling_le⟩
  obtain ⟨ν,hν,herr⟩ := hobs N hN Ω Q ξ hξ v (Interval.weakCoupling_mono hw hū₀) hN' μ hμ
  refine ⟨ν,hν,?_⟩
  have hpoly := polynomial_distance hu.le hu₁
    (P N) B (fun j hj => (hB j hj).2.2 N hN)
  have hlast : weightedVariation 1 (u ^ K • B K) ≤ ENNReal.ofReal (C * u ^ K) := by
    rw [weightedVariation_smul, abs_of_nonneg (pow_nonneg hu.le _), mul_comm C, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (hB K le_rfl).2.1
  have heq : expansionPolynomial K u B = expansionPolynomial k u B + u ^ K • B K := by
    unfold expansionPolynomial
    rw [show K + 1 = k + 1 + 1 by rfl, Finset.sum_range_succ]
  change weightedVariation 1 (ν - expansionPolynomial k u B) ≤ ENNReal.ofReal (C' * u ^ K)
  rw [show ν - expansionPolynomial k u B =
    (ν - expansionPolynomial K u (P N)) +
      (expansionPolynomial K u (P N) - expansionPolynomial K u B) + u ^ K • B K by rw [heq]; abel]
  refine (weightedVariation_add 1 _ _).trans ((add_le_add
    ((weightedVariation_add 1 _ _).trans (add_le_add herr hpoly)) hlast).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ D * (2 * u ^ K) + ((K : ℝ) + 1) * (C * u ^ K) + C * u ^ K := by
      have hfirst : D * (1 + (N : ℝ)) ^ D *
          (u ^ (K + 1) + Real.exp (-c * N)) ≤ D * (2 * u ^ K) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left he hD.le
      exact add_le_add_left (add_le_add hfirst
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNrate hC.le) (by positivity))) _
    _ = _ := by dsimp only [C']; ring

end KPZ.Expansion
