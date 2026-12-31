module

public import SigmaModel.Proofs.Spin.Covariance.ActualTransfer
public import SigmaModel.Proofs.Spin.Covariance.NearRows

/-! L3699–L3702. Pairing the two transferred sharp companions on separated
supports gives an exponential factor at the transfer scale. -/

public section

namespace SigmaModel.SpinCovarianceProof

open SpinErrorFieldsBounds SpinPredictionBounds
open scoped ENNReal

/-- An injectivity-free form of the derivative budget of a restricted test. -/
theorem constant_derivative_majorant {S I : Type} [Fintype S] [Fintype I] [DecidableEq S]
    [DecidableEq I] {n : ℕ} (μ : MeasureTheory.Measure (Config I n))
    [MeasureTheory.IsProbabilityMeasure μ]
    (ι : S → I) (F : (S → Amb n) → Tensor n 1) (hF : SpinCOne F)
    (m : S → ℝ) (hm : ∀ y, 0 ≤ m y)
    (hd : ∀ q y, spinSiteDeriv F q y ≤ ENNReal.ofReal (m y)) :
    Nonempty (DerivativeMajorant μ (fun v => F (fun y => v (ι y)))
      (fun y => ∑ s ∈ Finset.univ.filter (fun s => ι s = y), m s)) := by
  let w := fun y => ∑ s ∈ Finset.univ.filter (fun s => ι s = y), m s
  refine ⟨⟨fun y _ => w y,fun y _ => Finset.sum_nonneg fun s _ => hm s,
    fun y q => siteDeriv_restrict_le ι F hF q y m hm (hd _),
    fun _ => MeasureTheory.integrable_const _,fun y => ?_⟩⟩
  simp [MeasureTheory.integral_const,w]

/-- The spatial factor in the far companion covariance, before taking
expectation. Both rows have Euclidean support radius r/10. -/
theorem separated_envelope_sum {G S S' : Type} [Fintype G] [Fintype S] [Fintype S']
    [DecidableEq G] [AddCommGroup G]
    (T : Periods G) (o o' : G) (r σ c K g : ℝ) (hr : 0 ≤ r) (hσ : 0 < σ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (_hg : 0 ≤ g) (hfar : r/2 < T.dist o o')
    (ι : S → G) (ι' : S' → G) (m : S → ℝ) (m' : S' → ℝ)
    (hm : ∀ y, 0 ≤ m y) (hm' : ∀ y, 0 ≤ m' y)
    (hs : ∀ y, m y ≠ 0 → T.dist o (ι y) ≤ r/10)
    (hs' : ∀ y, m' y ≠ 0 → T.dist o' (ι' y) ≤ r/10) :
    (∑ v, (K*g^2*∑ y, Real.exp (-c*T.dist v (ι y)/σ^6)*
        spinDecay (T.dist v (ι y))*m y)*
      (∑ z ∈ Finset.univ.filter (fun z => ι' z = v), m' z)) ≤
      K*g^2*Real.exp (-c*r/(σ^6*5))*(∑ y, m y)*(∑ z, m' z) := by
  classical
  let w := fun v => K*g^2*∑ y, Real.exp (-c*T.dist v (ι y)/σ^6)*
      spinDecay (T.dist v (ι y))*m y
  have he : (∑ v, w v*(∑ z ∈ Finset.univ.filter (fun z => ι' z = v), m' z)) =
      ∑ z, w (ι' z)*m' z := by
    simp only [Finset.mul_sum,Finset.sum_filter,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change _ ≤ _
  rw [show _ = _ from he]
  have hbound (z : S') : w (ι' z)*m' z ≤
      K*g^2*Real.exp (-c*r/(σ^6*5))*(∑ y, m y)*m' z := by
    by_cases hz : m' z = 0
    · simp [hz]
    have hw : w (ι' z) ≤ K*g^2*Real.exp (-c*r/(σ^6*5))*(∑ y, m y) := by
      unfold w
      rw [mul_assoc (K*g^2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : m y = 0
      · simp [hy]
      have hd := Tools.dist_nonneg T (ι' z) (ι y)
      have ht := Tools.dist_triangle T o (ι y) o'
      have ht' := Tools.dist_triangle T (ι y) (ι' z) o'
      rw [Tools.dist_symm T (ι y) (ι' z),Tools.dist_symm T (ι' z) o'] at ht'
      have hsep : r/5 ≤ T.dist (ι' z) (ι y) := by
        linarith only [hr,hfar,ht,ht',hs y hy,hs' z hz]
      have hexp : Real.exp (-c*T.dist (ι' z) (ι y)/σ^6) ≤
          Real.exp (-c*r/(σ^6*5)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonpos_left hsep (neg_nonpos.mpr hc)
        apply (div_le_div_iff₀ (by positivity : 0 < σ^6) (by positivity : 0 < σ^6*5)).2
        nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ σ^6)]
      refine mul_le_mul_of_nonneg_right ?_ (hm y)
      exact (mul_le_of_le_one_right (Real.exp_nonneg _) (decay_le_one hd)).trans hexp
    exact mul_le_mul_of_nonneg_right hw (hm' z)
  exact (Finset.sum_le_sum (fun z _ => hbound z)).trans_eq (by rw [← Finset.mul_sum])

end SigmaModel.SpinCovarianceProof
