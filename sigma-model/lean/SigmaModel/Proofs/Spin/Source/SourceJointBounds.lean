module

public import SigmaModel.Proofs.Spin.Source.ActionGrowth
public import SigmaModel.Proofs.Spin.Source.ActionResidual
public import SigmaModel.Proofs.Spin.Source.ActionAssembly
public import SigmaModel.Proofs.Spin.Source.ScalarMoments

/-!
# Uniform bounds for the actual fine/coarse action arrays
L3472–L3489. Bundle the chart geometry, coefficient budgets, and free
Gaussian bounds used together in each of the connected insertions.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

structure SourceJointBounds {I J : Type} [Fintype I] [Fintype J]
    (dist : I ⊕ J → I ⊕ J → ℝ) (o : I) (P : Matrix I I ℝ) (u h : I → ℝ)
    (w v : J → ℝ) (K M σ η : ℝ) : Prop where
  nonnegSymm : ∀ i j, 0 ≤ dist i j ∧ dist i j = dist j i
  self : ∀ i, dist i i = 0
  triangle : ∀ i j t, dist i t ≤ dist i j + dist j t
  covariance : P.PosSemidef
  diagonal : ∀ i, P i i ≤ K
  row : ∀ i, ∑ j, Real.exp (η * dist (Sum.inl i) (Sum.inl j)) * |P i j| ≤ K
  mean : ∀ i, |Sum.elim u w i| ≤ M * (1 + dist (Sum.inl o) i) ^ 2
  direction : ∀ i, |Sum.elim h v i| ≤ M * (1 + dist (Sum.inl o) i) ^ 2
  meanSup : ∀ i, |u i| ≤ K * σ ^ 12
  card : (Fintype.card (I ⊕ J) : ℝ) ≤ K * σ ^ 20
  fineDirection : ‖h‖ ≤ K * σ ^ 20
  coarse : ‖w‖ ≤ K * σ ^ 20
  coarseDirection : ‖v‖ ≤ K * σ ^ 20

/-- Continuous functions obeying a polynomial growth bound and their
products are integrable under the free chart law. -/
theorem chart_growth_integrable {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (u : I → ℝ) (F G : (I → ℝ) → ℝ)
    (hF : Continuous F) (hG : Continuous G) (B : ℝ) (m : ℕ)
    (hB : 0 ≤ B) (hf : ∀ z, |F z| ≤ B * (1 + ‖z‖) ^ m)
    (hg : ∀ z, |G z| ≤ B * (1 + ‖z‖) ^ m) :
    Integrable F (gaussianCoords u P) ∧
      Integrable (fun z => F z * G z) (gaussianCoords u P) := by
  refine ⟨Homotopy.gaussian_integrable_of_growth hF u P (C := B) (k := m) (fun z => ?_), ?_⟩
  · simpa only [Real.norm_eq_abs] using hf z
  · apply Homotopy.gaussian_integrable_of_growth (hF.mul hG) u P
      (C := B ^ 2) (k := 2 * m)
    intro z
    change ‖F z * G z‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, Nat.mul_comm 2 m, pow_mul, ← mul_pow, pow_two]
    exact mul_le_mul (hf z) (hg z) (abs_nonneg _) (by positivity)

/-- The actual joint action and test coefficients have a common global
polynomial growth envelope. -/
theorem source_joint_global {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
    (hm : 0 < m) (hm' : m ≤ 2)
    (K M σ η : ℝ) (hK : 1 ≤ K) (hσ : 1 ≤ σ) (hη : 0 < η)
    (dist : I ⊕ J → I ⊕ J → ℝ) (o : I) (P : Matrix I I ℝ) (u h : I → ℝ)
    (w v : J → ℝ) (H : SourceJointBounds dist o P u h w v K M σ η)
    (A : (Fin m → I) → ℝ) (D₂ : (Fin 2 → I ⊕ J) → ℝ)
    (D₄ : (Fin 4 → I ⊕ J) → ℝ)
    (hA : spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o A ≤ K)
    (h₂ : ∀ i, spinWickIncident dist η i D₂ ≤ K)
    (h₄ : ∀ i, spinWickIncident dist η i D₄ ≤ K) :
    let a := fun z => spinWickEval D₂ (Sum.elim z w) + spinWickEval D₄ (Sum.elim z w)
    let da := fun z => fderiv ℝ (spinWickEval D₂) (Sum.elim z w) (Sum.elim h v) +
      fderiv ℝ (spinWickEval D₄) (Sum.elim z w) (Sum.elim h v)
    let f := spinWickEval A
    let df := fun z => fderiv ℝ f z h
    ∀ z, |a z| + |da z| + |f z| + |df z| ≤
      (15 * K ^ 2 * (1 + K ^ 2) ^ 4) * σ ^ 100 * (1 + ‖z‖) ^ 4 := by
  intro a da f df z
  have hK₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hKK : K ≤ K ^ 2 := le_self_pow₀ hK (by decide)
  have hσp : 1 ≤ σ ^ 20 := one_le_pow₀ hσ
  have hA' := (anchor_total_mass A _ η o (fun i => (H.nonnegSymm _ _).1) hη.le).trans hA
  have hmass₂ := (incident_total_mass (by decide : 0 < 2) D₂ dist η K
    (fun i j => (H.nonnegSymm i j).1) hη.le h₂).trans
      (mul_le_mul_of_nonneg_right H.card (zero_le_one.trans hK))
  have hmass₄ := (incident_total_mass (by decide : 0 < 4) D₄ dist η K
    (fun i j => (H.nonnegSymm i j).1) hη.le h₄).trans
      (mul_le_mul_of_nonneg_right H.card (zero_le_one.trans hK))
  have hbound₂ : (∑ v, |D₂ v|) ≤ K ^ 2 * σ ^ 20 := hmass₂.trans_eq (by ring)
  have hbound₄ : (∑ v, |D₄ v|) ≤ K ^ 2 * σ ^ 20 := hmass₄.trans_eq (by ring)
  have hb := mul_le_mul_of_nonneg_right hKK (show 0 ≤ σ ^ 20 by positivity)
  have H₂ := joint_polynomial_growth (by decide : 0 < 2) (by decide : 2 ≤ 4)
    D₂ (K ^ 2) σ hK₂ hσ hbound₂ w v h (H.coarse.trans hb) (H.coarseDirection.trans hb)
    (H.fineDirection.trans hb) z
  have H₄ := joint_polynomial_growth (by decide : 0 < 4) (by decide : 4 ≤ 4)
    D₄ (K ^ 2) σ hK₂ hσ hbound₄ w v h (H.coarse.trans hb) (H.coarseDirection.trans hb)
    (H.fineDirection.trans hb) z
  have Hf := fine_polynomial_growth hm (hm'.trans (by decide)) A (K ^ 2) σ hK₂ hσ
    (hA'.trans (hKK.trans (le_mul_of_one_le_right (by positivity) hσp))) h
      (H.fineDirection.trans hb) z
  change |a z| + |da z| + |f z| + |df z| ≤ _
  dsimp only [a, da, f, df]
  have h₁ := abs_add_le (spinWickEval D₂ (Sum.elim z w)) (spinWickEval D₄ (Sum.elim z w))
  have h₂' := abs_add_le (fderiv ℝ (spinWickEval D₂) (Sum.elim z w) (Sum.elim h v))
    (fderiv ℝ (spinWickEval D₄) (Sum.elim z w) (Sum.elim h v))
  linarith only [H₂, H₄, Hf, h₁, h₂']

/-- An individual joint action coefficient is bounded before summation. -/
theorem source_joint_component_growth {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
    (hm : 0 < m) (hm' : m ≤ 4)
    (K M σ η : ℝ) (hK : 1 ≤ K) (hσ : 1 ≤ σ) (hη : 0 < η)
    (dist : I ⊕ J → I ⊕ J → ℝ) (o : I) (P : Matrix I I ℝ) (u h : I → ℝ)
    (w v : J → ℝ) (H : SourceJointBounds dist o P u h w v K M σ η)
    (D : (Fin m → I ⊕ J) → ℝ) (hD : ∀ i, spinWickIncident dist η i D ≤ K)
    (z : I → ℝ) :
    |spinWickEval D (Sum.elim z w)| +
      |fderiv ℝ (spinWickEval D) (Sum.elim z w) (Sum.elim h v)| ≤
        5 * K ^ 2 * (1 + K ^ 2) ^ 4 * σ ^ 100 * (1 + ‖z‖) ^ 4 := by
  have hKK : K ≤ K ^ 2 := le_self_pow₀ hK (by decide)
  have hb := mul_le_mul_of_nonneg_right hKK (show 0 ≤ σ ^ 20 by positivity)
  have hmass := (incident_total_mass hm D dist η K
    (fun i j => (H.nonnegSymm i j).1) hη.le hD).trans
      (mul_le_mul_of_nonneg_right H.card (zero_le_one.trans hK))
  exact joint_polynomial_growth hm hm' D (K ^ 2) σ (one_le_pow₀ hK) hσ
    (hmass.trans_eq (by ring)) w v h (H.coarse.trans hb)
    (H.coarseDirection.trans hb) (H.fineDirection.trans hb) z

end SigmaModel.SpinSource
