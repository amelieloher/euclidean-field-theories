module

public import SigmaModel.Proofs.Spin.Covariance.VectorPairing
public import SigmaModel.Proofs.Spin.Covariance.HarmonicBudget
public import SigmaModel.Proofs.Spin.SameAncestor.TiltMoments

/-! L3693–L3698. The fourth-order correction is a sum of connected
covariances and connected triples, with no volume loss. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinSameAncestor SpinSource
open scoped RealInnerProductSpace ENNReal

/-- Linearity in the inserted third factor at finite moments. -/
theorem contracted_triple_add {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → E} {u v : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    spinContractedTriple μ f g (u+v) =
      spinContractedTriple μ f g u + spinContractedTriple μ f g v := by
  have h := triple_difference μ hf hg hf hg (hu.add hv) hu
  simp only [sub_self, spinContractedTriple, Pi.zero_apply, integral_zero,
    inner_zero_left, inner_zero_right, zero_mul, add_zero, zero_add, add_sub_cancel_left] at h
  unfold spinContractedTriple
  linarith

/-- The five terms of the correction share a positive decay rate. -/
theorem mixed_correction_bound (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {n : ℕ} (dist : I ⊕ J → I ⊕ J → ℝ),
      (∀ i j, 0 ≤ dist i j ∧ dist i j = dist j i) →
      (∀ i, dist i i = 0) → (∀ i j k, dist i k ≤ dist i j+dist j k) →
      ∀ (o o' : I) (P : Matrix I I ℝ) (u : I → ℝ) (w : J → ℝ) (M : ℝ),
      P.PosSemidef → 1 ≤ M →
      (∀ i, ∑ j, Real.exp (η*dist (Sum.inl i) (Sum.inl j))*|P i j| ≤ K) →
      (∀ i, |Sum.elim u w i| ≤ M*(1+dist (Sum.inl o) i)^2) →
      ∀ (A B : ∀ m : Fin 5, (Fin 1 → Fin n) → (Fin m.val → I) → ℝ)
        (D₂ : (Fin 2 → I ⊕ J) → ℝ) (D₄ : (Fin 4 → I ⊕ J) → ℝ),
      (∀ m j, spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o (A m j) ≤ K) →
      (∀ m j, spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o' (B m j) ≤ K) →
      (∀ i, spinWickIncident dist η i D₂ ≤ K) →
      (∀ i, spinWickIncident dist η i D₄ ≤ K) →
      let μ := gaussianCoords u P
      let U₂ := fun z => spinWickEval D₂ (Sum.elim z w)
      let U₄ := fun z => spinWickEval D₄ (Sum.elim z w)
      MemLp (harmonicSeries A 1) 4 μ → MemLp (harmonicSeries B 1) 4 μ →
      MemLp U₂ 2 μ → MemLp U₄ 2 μ →
      |(∑ m ∈ Finset.Icc 1 3,
          spinContractedCovariance μ (harmonicSeries A m) (harmonicSeries B (4-m))) -
        spinContractedTriple μ (harmonicSeries A 1) (harmonicSeries B 1) (U₂+U₄)| ≤
        C*(Fintype.card (Fin 1 → Fin n) : ℝ)*M^6*Real.exp (-c*dist (Sum.inl o) (Sum.inl o')) := by
  obtain ⟨c₁,C₁,hc₁,hC₁,H₁⟩ := mixed_vector_pairing 1 3 2 η K hη hK
  obtain ⟨c₂,C₂,hc₂,hC₂,H₂⟩ := mixed_vector_pairing 2 2 2 η K hη hK
  obtain ⟨c₃,C₃,hc₃,hC₃,H₃⟩ := mixed_vector_pairing 3 1 2 η K hη hK
  obtain ⟨c₄,C₄,hc₄,hC₄,H₄⟩ := mixed_vector_joint_triple 1 1 2 2 η K hη hK
  obtain ⟨c₅,C₅,hc₅,hC₅,H₅⟩ := mixed_vector_joint_triple 1 1 4 2 η K hη hK
  let c := min c₁ (min c₂ (min c₃ (min c₄ c₅)))
  let C := (C₁+C₂+C₃)*K^2+(C₄+C₅)*K^3
  refine ⟨c,C,by dsimp [c]; positivity,by dsimp [C]; positivity,?_⟩
  intro I J _ _ _ _ n dist hd hs ht o o' P u w M hP hM hrow hmean A B D₂ D₄ hA hB h₂ h₄
    μ U₂ U₄ hA₄ hB₄ hU₂ hU₄
  let d := fun i j : I => dist (Sum.inl i) (Sum.inl j)
  let R := d o o'
  have hR : 0 ≤ R := (hd _ _).1
  have hD : ∀ i j, 0 ≤ d i j ∧ d i j = d j i := fun i j => hd _ _
  have hS : ∀ i, d i i = 0 := fun i => hs _
  have hT : ∀ i j k, d i k ≤ d i j+d j k := fun i j k => ht _ _ _
  have hmu : ∀ i, |u i| ≤ M*(1+d o i)^2 := fun i => hmean (Sum.inl i)
  have h₁ := H₁ d hD hS hT o o' P u M hP hM hrow hmu (A 1) (B 3) K hK.le
    (hA 1) (hB 3)
  have h₂' := H₂ d hD hS hT o o' P u M hP hM hrow hmu (A 2) (B 2) K hK.le
    (hA 2) (hB 2)
  have h₃ := H₃ d hD hS hT o o' P u M hP hM hrow hmu (A 3) (B 1) K hK.le
    (hA 3) (hB 1)
  have h₄' := H₄ dist hd hs ht o o' P u w M hP hM hrow hmean (A 1) (B 1)
    D₂ K K hK.le hK.le (hA 1) (hB 1) h₂
  have h₅ := H₅ dist hd hs ht o o' P u w M hP hM hrow hmean (A 1) (B 1)
    D₄ K K hK.le hK.le (hA 1) (hB 1) h₄
  have hE {a : ℝ} (ha : c ≤ a) : Real.exp (-a*R) ≤ Real.exp (-c*R) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hR])
  have hpow : M^4 ≤ M^6 := pow_le_pow_right₀ hM (by decide)
  have hc₁' : c ≤ c₁ := by dsimp [c]; exact min_le_left _ _
  have hc₂' : c ≤ c₂ := by dsimp [c]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hc₃' : c ≤ c₃ := by
    dsimp [c]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hc₄' : c ≤ c₄ := by
    dsimp [c]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hc₅' : c ≤ c₅ := by
    dsimp [c]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  let card := (Fintype.card (Fin 1 → Fin n) : ℝ)
  have hbound (a D : ℝ) (hD : 0 ≤ D) (ha : c ≤ a) :
      D*card*K^2*M^4*Real.exp (-a*R) ≤ D*card*K^2*M^6*Real.exp (-c*R) := by
    gcongr
  have B₁ := h₁.trans (hbound c₁ C₁ hC₁.le hc₁')
  have B₂ := h₂'.trans (hbound c₂ C₂ hC₂.le hc₂')
  have B₃ := h₃.trans (hbound c₃ C₃ hC₃.le hc₃')
  have B₄ := h₄'.trans (show C₄*card*K^2*K*M^4*Real.exp (-c₄*R) ≤
    C₄*card*K^3*M^6*Real.exp (-c*R) by
      calc
        _ = C₄*card*K^3*M^4*Real.exp (-c₄*R) := by ring
        _ ≤ _ := by gcongr)
  have B₅ := h₅.trans (show C₅*card*K^2*K*M^6*Real.exp (-c₅*R) ≤
    C₅*card*K^3*M^6*Real.exp (-c*R) by
      calc
        _ = C₅*card*K^3*M^6*Real.exp (-c₅*R) := by ring
        _ ≤ _ := by gcongr)
  rw [contracted_triple_add μ hA₄ hB₄ hU₂ hU₄]
  rw [show Finset.Icc 1 3 = {1,2,3} from by decide]
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3}:Finset ℕ)),Finset.sum_singleton]
  change |(spinContractedCovariance μ (vectorWickEval (A 1)) (vectorWickEval (B 3)) +
    (spinContractedCovariance μ (vectorWickEval (A 2)) (vectorWickEval (B 2)) +
    spinContractedCovariance μ (vectorWickEval (A 3)) (vectorWickEval (B 1)))) -
    (spinContractedTriple μ (vectorWickEval (A 1)) (vectorWickEval (B 1)) U₂ +
      spinContractedTriple μ (vectorWickEval (A 1)) (vectorWickEval (B 1)) U₄)| ≤ _
  refine (abs_sub _ _).trans ?_
  change |spinContractedCovariance μ (vectorWickEval (A 1)) (vectorWickEval (B 3))| ≤ _ at B₁
  change |spinContractedCovariance μ (vectorWickEval (A 2)) (vectorWickEval (B 2))| ≤ _ at B₂
  change |spinContractedCovariance μ (vectorWickEval (A 3)) (vectorWickEval (B 1))| ≤ _ at B₃
  change |spinContractedTriple μ (vectorWickEval (A 1)) (vectorWickEval (B 1)) U₂| ≤ _ at B₄
  change |spinContractedTriple μ (vectorWickEval (A 1)) (vectorWickEval (B 1)) U₄| ≤ _ at B₅
  change _ ≤ C*card*M^6*Real.exp (-c*R)
  dsimp only [C]
  nlinarith only [B₁,B₂,B₃,B₄,B₅,abs_add_le
    (spinContractedCovariance μ (vectorWickEval (A 1)) (vectorWickEval (B 3)))
    (spinContractedCovariance μ (vectorWickEval (A 2)) (vectorWickEval (B 2))+
      spinContractedCovariance μ (vectorWickEval (A 3)) (vectorWickEval (B 1))),
    abs_add_le (spinContractedCovariance μ (vectorWickEval (A 2)) (vectorWickEval (B 2)))
      (spinContractedCovariance μ (vectorWickEval (A 3)) (vectorWickEval (B 1))),
    abs_add_le (spinContractedTriple μ (vectorWickEval (A 1)) (vectorWickEval (B 1)) U₂)
      (spinContractedTriple μ (vectorWickEval (A 1)) (vectorWickEval (B 1)) U₄)]

end SigmaModel.SpinCovarianceProof
