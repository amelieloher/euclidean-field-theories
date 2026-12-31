module

public import SigmaModel.Proofs.Spin.Covariance.FarField
public import SigmaModel.Proofs.Spin.Covariance.SpatialThresholds
public import SigmaModel.Proofs.Spin.Prediction.LiftedMoments

/-! L3699–L3702. The weak divergence field of one sharp companion
pairs only with sites in the other sharp companion's support. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory Bg SpinPredictionBounds SpinErrorFieldsBounds ObsTorus
open scoped ENNReal

/-- The transferred covariance of two separated companions, before the
superpolynomial tail is absorbed. -/
theorem far_companion_covariance {L n i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {D : SpinAuxiliary L (spinRadius 1 (b i)) n} {Cd c M : ℝ}
    (H : StepCovarianceTransfer X g b β D Cd c M)
    (hCd : 0 ≤ Cd) (hc : 0 ≤ c) (hσ : 0 < D.σ) (hb : 0 < b i)
    (μ : Measure (Config (X.Grp (i+1)) n)) [IsProbabilityMeasure μ]
    (π : Kernel (Config (X.Grp (i+1)) n) (Config (X.Grp i) n)) [IsMarkovKernel π]
    (ν : Measure (Config (X.Grp i) n)) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving Prod.snd (μ ⊗ₘ π) ν)
    (hμ : μ = X.locMarginal g b β (i+1)) (hπ : π = LocHistoryProof.bayesKernel X g b β i)
    (o o' : Lattice) (F : (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (G : (spinWindow o' (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (hF : SpinCOne F) (hG : SpinCOne G)
    (hFB : ∀ q, ‖F (ambientConfig q)‖ ≤ 1) (hGB : ∀ q, ‖G (ambientConfig q)‖ ≤ 1)
    (m : spinWindow o (spinRadius 1 (b i)) → ℝ)
    (m' : spinWindow o' (spinRadius 1 (b i)) → ℝ)
    (hm₀ : ∀ y, 0 ≤ m y) (hm₀' : ∀ y, 0 ≤ m' y)
    (hm : ∀ q y, spinSiteDeriv F q y ≤ ENNReal.ofReal (m y))
    (hm' : ∀ q y, spinSiteDeriv G q y ≤ ENNReal.ofReal (m' y))
    (B : ℝ) (hB : 0 ≤ B) (hmB : ∑ y, m y ≤ B) (hmB' : ∑ y, m' y ≤ B)
    (hs : ∀ y, m y ≠ 0 → euclNorm (y.1-o) ≤ (spinRadius 1 (b i):ℝ)/10)
    (hs' : ∀ y, m' y ≠ 0 → euclNorm (y.1-o') ≤ (spinRadius 1 (b i):ℝ)/10)
    (hfar : (spinRadius 1 (b i):ℝ)/2 < (X.per i).dist ((X.per i).proj o) ((X.per i).proj o')) :
    let f := fun v => F (ambientConfig (spinRestrict (X.per i)
      (spinWindow o (spinRadius 1 (b i))) v))
    let h := fun v => G (ambientConfig (spinRestrict (X.per i)
      (spinWindow o' (spinRadius 1 (b i))) v))
    |∫ V, spinContractedCovariance (π V) f h ∂μ| ≤
      (Fintype.card (Fin 1 → Fin n) : ℝ)*
        (Cd*spinNoise (b i)^2*Real.exp (-c*(spinRadius 1 (b i):ℝ)/(D.σ^6*5))*B^2+
          2*Cd*(1+B)*(b i)^(-M)) := by
  classical
  intro f h
  subst μ
  subst π
  let T := X.per i
  let S := spinWindow o (spinRadius 1 (b i))
  let S' := spinWindow o' (spinRadius 1 (b i))
  let μ := X.locMarginal (n := n) g b β (i+1)
  let π := LocHistoryProof.bayesKernel (n := n) X g b β i
  obtain ⟨U⟩ := step_vector_transfer H o F 1 m zero_le_one hF hFB
    (fun q y => ⟨hm₀ y,hm q y⟩)
  obtain ⟨W⟩ := constant_derivative_majorant ν (fun y : S' => T.proj y.1) G hG m' hm₀' hm'
  have hsup : sSup (insert 0 (Set.range m)) ≤ B := by
    apply csSup_le (by simp)
    rintro z (hz | ⟨y,rfl⟩)
    · simpa [hz] using hB
    · exact (Finset.single_le_sum (fun u _ => hm₀ u) (Finset.mem_univ y)).trans hmB
  have he : Cd*(b i)^(-M)*(1+sSup (insert 0 (Set.range m))) ≤
      Cd*(1+B)*(b i)^(-M) := by
    calc
      _ ≤ Cd*(b i)^(-M)*(1+B) := mul_le_mul_of_nonneg_left (add_le_add_right hsup 1)
        (mul_nonneg hCd (Real.rpow_nonneg hb.le _))
      _ = _ := by ring
  have hU := U.mono (fun _ => le_rfl) he
  have hw (v : X.Grp i) : 0 ≤ transferEnvelope X b D o Cd c m v := by
    unfold transferEnvelope
    exact mul_nonneg (mul_nonneg hCd (sq_nonneg _))
      (Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (decay_nonneg (Tools.dist_nonneg _ _ _))) (hm₀ y))
  have hf : StronglyMeasurable f := (continuous_config hF).stronglyMeasurable.comp_measurable
    (lift_measurePreserving T S ν).measurable
  have hcG := restrict_cOne (fun y : S' => T.proj y.1) G hG
  have hcov := vector_weak_covariance μ π ν hν f _ hcG 1 1 zero_le_one zero_le_one
    hf (fun _ => hFB _) (fun _ => hGB _) _ _ _ hw hU W
  have hsum := separated_envelope_sum T (T.proj o) (T.proj o') (spinRadius 1 (b i))
    D.σ c Cd (spinNoise (b i)) (Nat.cast_nonneg _) hσ hc hCd (noise_pos hb).le hfar
    (fun y : S => T.proj y.1) (fun y : S' => T.proj y.1) m m' hm₀ hm₀'
    (fun y hy => (dist_sub_le T o y.1).trans (by rw [← euclNorm_neg,neg_sub]; exact hs y hy))
    (fun y hy => (dist_sub_le T o' y.1).trans (by rw [← euclNorm_neg,neg_sub]; exact hs' y hy))
  change |∫ V, spinContractedCovariance (π V) f h ∂μ| ≤ _
  refine hcov.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hbound := hsum.trans (show _ ≤ Cd*spinNoise (b i)^2*
      Real.exp (-c*(spinRadius 1 (b i):ℝ)/(D.σ^6*5))*B^2 by
    have h := mul_le_mul hmB hmB' (Finset.sum_nonneg fun y _ => hm₀' y) hB
    have h' := mul_le_mul_of_nonneg_left h
      (show 0 ≤ Cd*spinNoise (b i)^2*Real.exp (-c*(spinRadius 1 (b i):ℝ)/(D.σ^6*5))
        by positivity)
    convert h' using 1 <;> ring)
  unfold transferEnvelope at *
  linarith only [hbound]

end SigmaModel.SpinCovarianceProof
