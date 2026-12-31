module

public import SigmaModel.Proofs.Spin.Covariance.Correction
public import SigmaModel.Proofs.Spin.Covariance.GaussianTilt
public import SigmaModel.Proofs.Spin.Source.PointJointBounds

/-! L3678–L3698. The chart action coefficient budget controls both the
Gaussian-tail replacement and the connected insertion. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinSource MeasureTheory

/-- Only the value estimates in the joint source budget are needed for a
covariance calculation, so its direction is fixed to zero. -/
structure MixedChartData {I J : Type} [Fintype I] [Fintype J]
    (dist : I ⊕ J → I ⊕ J → ℝ) (o : I) (P : Matrix I I ℝ) (u : I → ℝ)
    (w : J → ℝ) (K M σ η : ℝ) : Prop where
  bounds : SourceJointBounds dist o P u 0 w 0 K M σ η
  posDef : P.PosDef
  outputRoom : ‖w‖ ≤ σ^12

/-- The two action insertions have a polynomial envelope on the full array. -/
theorem action_value_growth {I J : Type} [Fintype I] [Fintype J]
    {dist : I ⊕ J → I ⊕ J → ℝ} {o : I} {P : Matrix I I ℝ} {u : I → ℝ}
    {w : J → ℝ} {K M σ η : ℝ} (H : MixedChartData dist o P u w K M σ η)
    (hK : 1 ≤ K) (hσ : 1 ≤ σ) (hη : 0 ≤ η)
    {m : ℕ} (hm : 0 < m) (hm' : m ≤ 4)
    (D : (Fin m → I ⊕ J) → ℝ) (hD : ∀ i, spinWickIncident dist η i D ≤ K)
    (z : I → ℝ) :
    |spinWickEval D (Sum.elim z w)| ≤
      5*K^2*(1+K^2)^4*σ^100*(1+‖z‖)^4 := by
  have hmass := (incident_total_mass hm D dist η K
    (fun i j => (H.bounds.nonnegSymm i j).1) hη hD).trans
    (mul_le_mul_of_nonneg_right H.bounds.card (by linarith : 0 ≤ K))
  have hw : ‖w‖ ≤ K^2*σ^20 := H.bounds.coarse.trans (by
    gcongr
    exact le_self_pow₀ hK (by decide))
  have hz : (0:ℝ) ≤ K^2*σ^20 := by positivity
  have h := joint_polynomial_growth hm hm' D (K^2) σ (one_le_pow₀ hK) hσ
    (hmass.trans_eq (by ring)) w 0 0 hw (by simpa using hz) (by simpa using hz) z
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans h

/-- The action insertions are continuous, including on the Gaussian tail. -/
theorem joint_insertion_continuous {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
    (D : (Fin m → I ⊕ J) → ℝ) (w : J → ℝ) :
    Continuous (fun z : I → ℝ => spinWickEval D (Sum.elim z w)) := by
  unfold spinWickEval
  apply continuous_finsetSum
  intro v _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro k _
  cases v k <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

/-- Fine coordinate cardinality is bounded by the joint array cardinality. -/
theorem MixedChartData.fineCard {I J : Type} [Fintype I] [Fintype J]
    {dist : I ⊕ J → I ⊕ J → ℝ} {o : I} {P : Matrix I I ℝ} {u : I → ℝ}
    {w : J → ℝ} {K M σ η : ℝ} (H : MixedChartData dist o P u w K M σ η) :
    (Fintype.card I : ℝ) ≤ K*σ^20 := by
  have h := H.bounds.card
  rw [Fintype.card_sum,Nat.cast_add] at h
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]

end SigmaModel.SpinCovarianceProof
