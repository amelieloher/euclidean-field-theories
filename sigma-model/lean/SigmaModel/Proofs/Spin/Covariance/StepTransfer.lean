module

public import SigmaModel.Proofs.Spin.Covariance.VectorTransfer
public import SigmaModel.Proofs.Spin.ErrorFields.Weights

/-! L3673 and L3708. The one-step transfer is used for both companions,
their component products, and the prediction tests at the same level. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory Bg SpinErrorFieldsBounds SpinPredictionBounds
open scoped ENNReal

/-- The conditional prediction used by the divergence transfer, including
its good-output convention. -/
@[expose] noncomputable def transferredPrediction {L n i : ℕ} [NeZero L]
    (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (o : Lattice)
    (f : (spinWindow o (spinRadius 1 (b i)) → Amb n) → ℝ)
    (V : Config (X.Grp (i+1)) n) : ℝ :=
  open Classical in
  if spinGood (b (i+1)) 3 (spinRestrict (X.per (i+1))
      (spinWindow ((g i).index o) (spinOutputRadius 1 (b (i+1)))) V) then
    D.predict (g i) (fun q => f (fun x => q (SpinContraction.inputLabel (g i) o x.1)))
      (SpinAuxiliary.pullOutput (L := L) (r := spinRadius 1 (b i))
        (X.per (i+1)) ((g i).index o) V)
  else 0

/-- Deterministic envelope of the transferred tangent field. -/
@[expose] noncomputable def transferEnvelope {L n i : ℕ} [NeZero L]
    (X : TorusChain) (b : ℕ → ℝ) (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (o : Lattice) (Cd c : ℝ) (m : spinWindow o (spinRadius 1 (b i)) → ℝ) (v : X.Grp i) : ℝ :=
  Cd*spinNoise (b i)^2*∑ y, Real.exp (-c*(X.per i).dist v ((X.per i).proj y.1)/D.σ^6)*
    spinDecay ((X.per i).dist v ((X.per i).proj y.1))*m y

/-- A fixed level of the transfer, at L¹, with constants and action shared
across all tests and all window centres. -/
structure StepCovarianceTransfer {L n i : ℕ} [NeZero L] (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (Cd c M : ℝ) : Prop where
  transfer : ∀ (o : Lattice)
    (f : (spinWindow o (spinRadius 1 (b i)) → Amb n) → ℝ)
    (A : ℝ) (m : spinWindow o (spinRadius 1 (b i)) → ℝ),
    0 ≤ A → SpinCOne f →
    (∀ q, |f (ambientConfig q)| ≤ A) →
    (∀ q y, 0 ≤ m y ∧ spinSiteDeriv f q y ≤ ENNReal.ofReal (m y)) →
    StronglyMeasurable (transferredPrediction X g b D o f) ∧
    Nonempty (ScalarTransfer (X.locMarginal (n := n) g b β (i+1))
      (LocHistoryProof.bayesKernel X g b β i)
      (fun q => f (ambientConfig (spinRestrict (X.per i)
        (spinWindow o (spinRadius 1 (b i))) q)))
      (transferredPrediction X g b D o f) (transferEnvelope X b D o Cd c m)
      (Cd*(b i)^(-M)*(A+sSup (insert 0 (Set.range m)))))

/-- Reduction of the envelope using the inverse-power convolution, valid
for prediction tests and their sharp companions. -/
theorem transfer_envelope_radial {L n i : ℕ} [NeZero L] (X : TorusChain)
    (b : ℕ → ℝ) (D : SpinAuxiliary L (spinRadius 1 (b i)) n)
    (o : Lattice) (Cd c A Cv : ℝ) (hCd : 0 ≤ Cd) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hσ : 0 < D.σ)
    (m : spinWindow o (spinRadius 1 (b i)) → ℝ)
    (hm : ∀ y, 0 ≤ m y ∧ m y ≤ A*spinDecay (euclNorm (y.1-o)))
    (hinj : Set.InjOn (X.per i).proj (spinWindow o (spinRadius 1 (b i))))
    (hconv : ∀ x y, ∑ v, spinDecay ((X.per i).dist x v)*spinDecay ((X.per i).dist v y) ≤
      Cv*spinDecay ((X.per i).dist x y)) (v : X.Grp i) :
    transferEnvelope X b D o Cd c m v ≤
      Cd*A*Cv*spinNoise (b i)^2*spinDecay ((X.per i).dist v ((X.per i).proj o)) := by
  have hsum := decay_window_sum (X.per i) hconv (spinWindow o (spinRadius 1 (b i))) o hinj v
  unfold transferEnvelope
  have h : (∑ y : spinWindow o (spinRadius 1 (b i)),
      Real.exp (-c*(X.per i).dist v ((X.per i).proj y.1)/D.σ^6)*
        spinDecay ((X.per i).dist v ((X.per i).proj y.1))*m y) ≤
      A*(∑ y : spinWindow o (spinRadius 1 (b i)),
        spinDecay ((X.per i).dist v ((X.per i).proj y.1))*spinDecay (euclNorm (y.1-o))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    have hd := Tools.dist_nonneg (X.per i) v ((X.per i).proj y.1)
    have he : Real.exp (-c*(X.per i).dist v ((X.per i).proj y.1)/D.σ^6) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hd) (by positivity))
    calc
      _ ≤ spinDecay ((X.per i).dist v ((X.per i).proj y.1))*m y := by
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (decay_nonneg hd) he) (hm y).1
      _ ≤ _ := by
        rw [← mul_assoc,mul_comm A, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hm y).2 (decay_nonneg hd)
  exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hsum hA))
    (by positivity)).trans_eq (by ring)

end SigmaModel.SpinCovarianceProof
