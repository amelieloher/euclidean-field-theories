module

public import SigmaModel.Proofs.Spin.Covariance.LevelRemainder
public import SigmaModel.Proofs.Spin.Covariance.ActualTransfer
public import SigmaModel.Proofs.Spin.Covariance.Spatial

/-! L3704–L3715. The two remainder covariances gain two spatial powers
by pairing the integrated derivative with a transferred radial field. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory Bg
open scoped RealInnerProductSpace ENNReal

theorem contracted_covariance_comm {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) (f g : Ω → E) :
    spinContractedCovariance μ f g = spinContractedCovariance μ g f := by
  unfold spinContractedCovariance
  simp_rw [real_inner_comm]

/-- Spatial pairing of a transferred radial field with a quadratic remainder. -/
theorem radial_remainder_covariance {I Y : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup I] [MeasurableSpace Y] {n : ℕ}
    (T : Periods I) (μ : Measure Y) [IsProbabilityMeasure μ]
    (π : Kernel Y (Config I n)) [IsMarkovKernel π] (ν : Measure (Config I n))
    (hν : MeasurePreserving Prod.snd (μ ⊗ₘ π) ν)
    (f : Config I n → Tensor n 1) (G : (I → Amb n) → Tensor n 1) (hG : SpinCOne G)
    (A B W R E g τ C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hf : StronglyMeasurable f) (hfB : ∀ q, ‖f q‖ ≤ A)
    (hGB : ∀ q : Config I n, ‖G (ambientConfig q)‖ ≤ B)
    (x y : I) (hMass : ∀ z, ∑ v, (1+T.dist v z)^2*spinDecay (T.dist v z) ≤ C)
    (H : VectorTransfer μ π f (fun v => W*g^2*spinDecay (T.dist v y)) (E*τ))
    (D : DerivativeMajorant ν G (fun v => R*g^2/(1+T.dist x v)^2)) :
    |∫ V, spinContractedCovariance (π V) f (fun q => G (ambientConfig q)) ∂μ| ≤
      (Fintype.card (Fin 1 → Fin n) : ℝ)*
        (W*R*C*g^4/(1+T.dist x y)^2+2*B*E*τ) := by
  have hK (v z : I) : 0 ≤ spinDecay (T.dist v z) := by
    exact SpinErrorFieldsBounds.decay_nonneg (Tools.dist_nonneg T v z)
  have h := vector_weak_covariance μ π ν hν f G hG A B hA hB hf hfB hGB _ _ _
    (fun v => mul_nonneg (mul_nonneg hW (sq_nonneg g)) (hK v y)) H D
  have hconv := convolution_inverse_square T.dist (Tools.dist_nonneg T) (Tools.dist_triangle T)
    (fun v z => spinDecay (T.dist v z)) hK C hMass x y
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : (∑ v, W*g^2*spinDecay (T.dist v y)*(R*g^2/(1+T.dist x v)^2)) =
      W*R*g^4*(∑ v, (1+T.dist x v)⁻¹^2*spinDecay (T.dist v y)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [inv_pow,div_eq_mul_inv]
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_left hconv (show 0 ≤ W*R*g^4 by positivity)
  linarith only [h,show W*R*g^4*(C/(1+T.dist x y)^2) =
    W*R*C*g^4/(1+T.dist x y)^2 by ring]

/-- Enlarge a vector transfer's residual using a uniform pointwise derivative bound. -/
theorem step_radial_transfer {L n i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {D : SpinAuxiliary L (spinRadius 1 (b i)) n} {Cd c M : ℝ}
    (H : StepCovarianceTransfer X g b β D Cd c M)
    (hCd : 0 ≤ Cd) (hc : 0 ≤ c) (hσ : 0 < D.σ) (hb : 0 < b i)
    (o : Lattice) (F : (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (A Q Cv : ℝ) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hF : SpinCOne F) (hB : ∀ q, ‖F (ambientConfig q)‖ ≤ A)
    (hD : ∀ q y, spinSiteDeriv F q y ≤
      ENNReal.ofReal (Q*spinDecay (euclNorm (y.1-o))))
    (hinj : Set.InjOn (X.per i).proj (spinWindow o (spinRadius 1 (b i))))
    (hconv : ∀ x y, ∑ v, spinDecay ((X.per i).dist x v)*spinDecay ((X.per i).dist v y) ≤
      Cv*spinDecay ((X.per i).dist x y)) :
    Nonempty (VectorTransfer (X.locMarginal (n := n) g b β (i+1))
      (LocHistoryProof.bayesKernel X g b β i)
      (fun q => F (ambientConfig (spinRestrict (X.per i)
        (spinWindow o (spinRadius 1 (b i))) q)))
      (fun v => Cd*Q*Cv*spinNoise (b i)^2*spinDecay ((X.per i).dist v ((X.per i).proj o)))
      ((Cd*(A+Q))*(b i)^(-M))) := by
  let m := fun y : spinWindow o (spinRadius 1 (b i)) => Q*spinDecay (euclNorm (y.1-o))
  have hm (y) : 0 ≤ m y ∧ m y ≤ Q := by
    have hn := ObsTorus.euclNorm_nonneg (y.1-o)
    exact ⟨mul_nonneg hQ (SpinErrorFieldsBounds.decay_nonneg hn),
      mul_le_of_le_one_right hQ (SpinErrorFieldsBounds.decay_le_one hn)⟩
  have hs : sSup (insert 0 (Set.range m)) ≤ Q := by
    apply csSup_le (by simp)
    rintro u (hu | ⟨y,rfl⟩)
    · simpa [hu] using hQ
    · exact (hm y).2
  obtain ⟨U⟩ := step_vector_transfer H o F A m hA hF hB (fun q y => ⟨(hm y).1,hD q y⟩)
  have he : Cd*(b i)^(-M)*(A+sSup (insert 0 (Set.range m))) ≤
      Cd*(A+Q)*(b i)^(-M) := by
    calc
      _ ≤ Cd*(b i)^(-M)*(A+Q) := mul_le_mul_of_nonneg_left (add_le_add_right hs A)
        (mul_nonneg hCd (Real.rpow_nonneg hb.le (-M)))
      _ = _ := by ring
  exact ⟨U.mono (transfer_envelope_radial X b D o Cd c Q Cv hCd hc hQ hσ m
    (fun y => ⟨(hm y).1,le_rfl⟩) hinj hconv) he⟩

end SigmaModel.SpinCovarianceProof
