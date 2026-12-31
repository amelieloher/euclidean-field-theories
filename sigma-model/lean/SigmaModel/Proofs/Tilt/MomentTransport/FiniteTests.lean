module

public import SigmaModel.Proofs.Entropy.Weak.MeanTransport

/-! Finite tests for mean transport on a finite anchor set, P2:L5294–5298,L5424. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.TiltMomentTransport

/-- Sufficiency of the mean monomial tests up to the given coordinate degree. -/
def MeanTestsSuffice (D : Type*) [Fintype D] (M : ℕ → ℝ) (c C p : ℝ)
    (ε : ℝ≥0∞) (K : ℕ) (δ : ℝ) : Prop :=
      ∀ (N : ℕ), 0 < N →
      ∀ (μ ν : Fin N → Measure (EuclideanSpace ℝ D))
        [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
      (∀ k i, Integrable (fun x => ‖x‖ ^ k) (μ i) ∧
        Integrable (fun x => ‖x‖ ^ k) (ν i) ∧
        (∫ x, ‖x‖ ^ k ∂μ i) + (∫ x, ‖x‖ ^ k ∂ν i) ≤ M k) →
      (∀ l i, Integrable (fun x => Real.exp (c * |x l|)) (ν i) ∧
        (∫ x, Real.exp (c * |x l|) ∂ν i) ≤ C) →
      (∀ a : D → ℕ, (∀ l, a l ≤ K) →
        (∑ i, |(∫ x, ∏ l, x l ^ a l ∂μ i) - (∫ x, ∏ l, x l ^ a l ∂ν i)|) /
          (N : ℝ) ≤ δ) →
      ∃ π : Fin N → Measure (EuclideanSpace ℝ D × EuclideanSpace ℝ D),
        (∀ i, Bg.IsCoupling (μ i) (ν i) (π i)) ∧
        (∑ i, ∫⁻ z, edist z.1 z.2 ^ p ∂π i) / (N : ℝ≥0∞) ≤ ε

/-- Uniform moment and exponential bounds reduce mean transport on any nonempty finite
array to finitely many mean monomial tests. The cutoff and tolerance are uniform in
the number of anchors. -/
theorem finite_mean_tests (D : Type*) [Fintype D] (M : ℕ → ℝ) (c C : ℝ) (hc : 0 < c)
    (p : ℝ) (hp : 1 ≤ p) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (K : ℕ) (δ : ℝ), 0 < δ ∧ MeanTestsSuffice D M c C p ε K δ := by
  classical
  unfold MeanTestsSuffice
  by_contra! h
  obtain ⟨N, hN, μ, ν, hμ, hν, hM, hC, htest, hbad⟩ :
      ∃ (N : ℕ → ℕ) (_ : ∀ j, 0 < N j)
        (μ ν : (j : ℕ) → Fin (N j) → Measure (EuclideanSpace ℝ D))
        (_ : ∀ j i, IsProbabilityMeasure (μ j i)) (_ : ∀ j i, IsProbabilityMeasure (ν j i))
        (_ : ∀ j k i, Integrable (fun x => ‖x‖ ^ k) (μ j i) ∧
          Integrable (fun x => ‖x‖ ^ k) (ν j i) ∧
          (∫ x, ‖x‖ ^ k ∂μ j i) + (∫ x, ‖x‖ ^ k ∂ν j i) ≤ M k)
        (_ : ∀ j l i, Integrable (fun x => Real.exp (c * |x l|)) (ν j i) ∧
          (∫ x, Real.exp (c * |x l|) ∂ν j i) ≤ C)
        (_ : ∀ j (a : D → ℕ), (∀ l, a l ≤ j) →
          (∑ i, |(∫ x, ∏ l, x l ^ a l ∂μ j i) - (∫ x, ∏ l, x l ^ a l ∂ν j i)|) /
            (N j : ℝ) ≤ ((j : ℝ) + 1)⁻¹),
        ∀ j (π : Fin (N j) → Measure (EuclideanSpace ℝ D × EuclideanSpace ℝ D)),
          (∀ i, Bg.IsCoupling (μ j i) (ν j i) (π i)) →
          ε < (∑ i, ∫⁻ z, edist z.1 z.2 ^ p ∂π i) / (N j : ℝ≥0∞) := by
    have hex := fun j : ℕ => h j ((j : ℝ) + 1)⁻¹ (by positivity)
    choose N hN μ ν hμ hν hM hC htest hbad using hex
    exact ⟨N, hN, μ, ν, hμ, hν, hM, hC, htest, hbad⟩
  have ht : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hmom (a : D → ℕ) : Tendsto (fun j =>
      (∑ i, |(∫ x, ∏ l, x l ^ a l ∂μ j i) - (∫ x, ∏ l, x l ^ a l ∂ν j i)|) /
        (N j : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun j => div_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg (N j))
    · filter_upwards [eventually_ge_atTop (∑ l, a l)] with j hj
      exact htest j a fun l => (Finset.single_le_sum (f := a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hj
  obtain ⟨J, hJ⟩ := EntropyMeanTransport.proof D N hN μ ν
    (fun k => ⟨M k, fun j i => hM j k i⟩)
    (fun l => ⟨c, C, hc, fun j i => hC j l i⟩) hmom p hp ε hε
  obtain ⟨π, hπ, hcost⟩ := hJ J le_rfl
  exact (not_lt_of_ge hcost) (hbad J π hπ)

/-- Reindex the finite mean test by a nonempty finite carrier. -/
theorem MeanTestsSuffice.on_fintype {D I : Type*} [Fintype D] [Fintype I] [Nonempty I]
    {M : ℕ → ℝ} {c C p : ℝ} {ε : ℝ≥0∞} {K : ℕ} {δ : ℝ}
    (ht : MeanTestsSuffice D M c C p ε K δ)
    (μ ν : I → Measure (EuclideanSpace ℝ D))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hM : ∀ k i, Integrable (fun x => ‖x‖ ^ k) (μ i) ∧
      Integrable (fun x => ‖x‖ ^ k) (ν i) ∧
      (∫ x, ‖x‖ ^ k ∂μ i) + (∫ x, ‖x‖ ^ k ∂ν i) ≤ M k)
    (hC : ∀ l i, Integrable (fun x => Real.exp (c * |x l|)) (ν i) ∧
      (∫ x, Real.exp (c * |x l|) ∂ν i) ≤ C)
    (hgap : ∀ a : D → ℕ, (∀ l, a l ≤ K) →
      (∑ i, |(∫ x, ∏ l, x l ^ a l ∂μ i) - (∫ x, ∏ l, x l ^ a l ∂ν i)|) /
        (Fintype.card I : ℝ) ≤ δ) :
    ∃ π : I → Measure (EuclideanSpace ℝ D × EuclideanSpace ℝ D),
      (∀ i, Bg.IsCoupling (μ i) (ν i) (π i)) ∧
      (∑ i, ∫⁻ z, edist z.1 z.2 ^ p ∂π i) / (Fintype.card I : ℝ≥0∞) ≤ ε := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨π, hπ, hcost⟩ := ht (Fintype.card I) Fintype.card_pos
    (fun i => μ (e.symm i)) (fun i => ν (e.symm i))
    (fun k i => hM k (e.symm i)) (fun l i => hC l (e.symm i)) (fun a ha => by
      rw [e.symm.sum_comp (fun i =>
        |(∫ x, ∏ l, x l ^ a l ∂μ i) - (∫ x, ∏ l, x l ^ a l ∂ν i)|)]
      exact hgap a ha)
  refine ⟨fun i => π (e i), fun i => ?_, ?_⟩
  · simpa only [e.symm_apply_apply] using hπ (e i)
  · rw [e.sum_comp (fun i => ∫⁻ z, edist z.1 z.2 ^ p ∂π i)]
    exact hcost

end SigmaModel.TiltMomentTransport
