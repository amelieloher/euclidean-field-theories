module

public import KPZ.Proofs.Sec06.Expansion.PlaneCancellation

/-! Cancellation of the long-initial coefficients after the torus and
plane variation limits, Step 5 of the proof of Theorem 6.4. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Expansion

/-- Product tests annihilated at each order of the observation expansion. -/
@[expose] public def CancelsProducts (a : ObservationShape) (k : ℕ) (T : ℝ) (l : ℝ≥0∞)
    (A : ℕ → PositionMeasures a.positions) : Prop :=
  ∀ j ≤ k, ∀ f : Fin a.positions → Plane → ℝ,
    (∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1) →
    ∀ J : Finset (Fin a.positions),
    (∀ i ∈ J, ∫ x, f i x ∂observationFreeLaw T (a.group i) = 0) →
    (2*j < J.card + a.firstPower + a.secondPower ∨
      j < (if 0 < a.firstPower then 1 else 0) + (if 0 < a.secondPower then 1 else 0)) →
    integrateSigned (A j) (fun X => ∏ i, f i (X i)) = 0

public theorem longInitialCancellation (η : Mollifier) (k n : ℕ)
    {c α a₀ C : ℝ} {N₀ : ℕ} {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ}
    (hc : 0 < c) (hs : ∀ m q, 3 ≤ αs m q) (ho : ∀ m r q, 3 ≤ αo m r q)
    {n₀ n₁ n₂ r₁ r₂ : ℕ} (hm : n₀+n₁+n₂+r₁+r₂ ≤ n) (T : Icc (0:ℝ) 1)
    (A : FiniteTorus → ℕ → PositionMeasures (n₀+n₁+n₂))
    (B : ℕ → PositionMeasures (n₀+n₁+n₂))
    (P : FiniteTorus → ℕ → ℕ → PositionMeasures (n₀+n₁+n₂))
    (hdata : ∀ p N, 1 ≤ N → Nonempty
      (PolynomialData η (k+1) n a₀ αs αo p.val.1 p.val.2 T N n₀ n₁ n₂ r₁ r₂ (P p N)))
    (hclose : ∀ p j, j ≤ k → ∀ N ≥ N₀, weightedVariation 1 (P p N j-A p j) ≤
      ENNReal.ofReal (C * Real.exp (-c*N))) {hα : 0 ≤ α}
    (hlim : ∀ j, j ≤ k → Tendsto (fun m => weightedVariation 1 (A (diagonalTorus hα m) j-B j))
      atTop (𝓝 0)) :
    let a : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
    (∀ p, CancelsProducts a k T p.val.2 (A p)) ∧ CancelsProducts a k T ⊤ B := by
  intro a
  have he : Tendsto (fun N : ℕ => ENNReal.ofReal (C*Real.exp (-c*N))) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc)).const_mul C
    simpa only [Function.comp_def,mul_zero,neg_mul,mul_comm c,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp hh
  have ht (p : FiniteTorus) : CancelsProducts a k T p.val.2 (A p) := by
    intro j hj f hf J hJ hdeg
    have hu := centered_product_unit f (fun i => (hf i).1) (fun i => (hf i).2.1) (fun i => (hf i).2.2)
    have hvar : Tendsto (fun N => weightedVariation 1 (P p N j-A p j)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
        (Eventually.of_forall fun _ => bot_le) (eventually_atTop.2 ⟨N₀,hclose p j hj⟩)
    apply tendsto_nhds_unique (variation_tendsto_test (fun N => P p N j) (A p j) hvar hu.1 hu.2.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    obtain ⟨D⟩ := hdata p N hN
    exact (D.product_zero p.property.2.2.1 p.property.2.2.2 p.property.1 p.property.2.1
      T.property hN (by omega) hs ho (j := j) (by omega) f hf J hJ hdeg).symm
  refine ⟨ht,?_⟩
  intro j hj f hf J hJ hdeg
  let μ (i : Fin (n₀+n₁+n₂)) := observationFreeLaw T (a.group i)
  have hμ (i : Fin (n₀+n₁+n₂)) : IsProbabilityMeasure (μ i) := by
    change IsProbabilityMeasure (freePositionLaw (if a.group i = 0 then 1+T.val else 1))
    exact freePositionLaw_probability (by split <;> linarith [T.property.1])
  exact plane_product_zero (fun N => A (diagonalTorus hα N) j) (B j) (hlim j hj) μ J
    (fun N g hg h => ht (diagonalTorus hα N) j hj g hg J h hdeg) f hf hJ

end KPZ.Expansion
