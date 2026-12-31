module

public import SigmaModel.Proofs.Spin.Covariance.LevelTest
public import SigmaModel.Proofs.Spin.Covariance.AssemblyBounds

/-! L3704–L3715. Recombine the two weak remainder covariances and the
companion covariance into the covariance of the prediction tests. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory Bg SpinPredictionBounds SpinErrorFieldsBounds
open scoped ENNReal

/-- The two remainder terms have the required scale once the level test
bounds and the radial convolution are known. -/
theorem assemble_level_covariance {n i : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (o o' : Lattice) (A R W E M C : ℝ)
    (S S' : Finset Lattice) (F G : (S → Amb n) → Tensor n 1)
    (F' G' : (S' → Amb n) → Tensor n 1)
    (H : CovarianceLevelTest (i := i) X g b β S o A R W E M F G)
    (H' : CovarianceLevelTest (i := i) X g b β S' o' A R W E M F' G')
    (hA : 1 ≤ A) (hR : 0 ≤ R) (hW : 0 ≤ W) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hb : 0 < b i)
    (μ : Measure (Config (X.Grp (i+1)) n)) [IsProbabilityMeasure μ]
    (π : Kernel (Config (X.Grp (i+1)) n) (Config (X.Grp i) n)) [IsMarkovKernel π]
    (hμ : μ = X.locMarginal g b β (i+1)) (hπ : π = LocHistoryProof.bayesKernel X g b β i)
    (hν : MeasurePreserving Prod.snd (μ ⊗ₘ π) (X.locMarginal g b β i))
    (hMass : ∀ z : X.Grp i, ∑ v, (1+(X.per i).dist v z)^2*spinDecay ((X.per i).dist v z) ≤ C)
    (lead K : ℝ) :
    let T := X.per i
    let f := fun q => liftedReadout T _ F (ambientConfig q)
    let h := fun q => liftedReadout T _ F' (ambientConfig q)
    let u := fun q => liftedReadout T _ G (ambientConfig q)
    let v := fun q => liftedReadout T _ G' (ambientConfig q)
    let s := spinNoise (b i)^4/(1+T.dist (T.proj o) (T.proj o'))^2+(b i)^(-M)
    |(∫ V, spinContractedCovariance (π V) u v ∂μ)-lead| ≤ K*s →
    |(∫ V, spinContractedCovariance (π V) f h ∂μ)-lead| ≤
      (K+2*(Fintype.card (Fin 1 → Fin n) : ℝ)*(W*R*C+2*(A+1)*E))*s := by
  classical
  intro T f h u v s hlead
  subst μ
  subst π
  let μ := X.locMarginal (n := n) g b β (i+1)
  let π := LocHistoryProof.bayesKernel (n := n) X g b β i
  let ν := X.locMarginal (n := n) g b β i
  have hf : StronglyMeasurable f := (continuous_config (restrict_cOne
    (fun y : S => T.proj y.1) F H.testCOne)).stronglyMeasurable
  have hh : StronglyMeasurable h := (continuous_config (restrict_cOne
    (fun y : S' => T.proj y.1) F' H'.testCOne)).stronglyMeasurable
  have hu : StronglyMeasurable u := (continuous_config (restrict_cOne
    (fun y : S => T.proj y.1) G H.companionCOne)).stronglyMeasurable
  have hv : StronglyMeasurable v := (continuous_config (restrict_cOne
    (fun y : S' => T.proj y.1) G' H'.companionCOne)).stronglyMeasurable
  have hfb (q) : ‖f q‖ ≤ A := H.testBound (spinRestrict T _ q)
  have hhb (q) : ‖h q‖ ≤ A := H'.testBound (spinRestrict T _ q)
  have hub (q) : ‖u q‖ ≤ 1 := H.companionBound (spinRestrict T _ q)
  have hvb (q) : ‖v q‖ ≤ 1 := H'.companionBound (spinRestrict T _ q)
  let N := liftedReadout T _ (F-G)
  let N' := liftedReadout T _ (F'-G')
  have hNb (q : Config (X.Grp i) n) : ‖N (ambientConfig q)‖ ≤ A+1 :=
    (norm_sub_le (f q) (u q)).trans (add_le_add (hfb q) (hub q))
  have hNb' (q : Config (X.Grp i) n) : ‖N' (ambientConfig q)‖ ≤ A+1 :=
    (norm_sub_le (h q) (v q)).trans (add_le_add (hhb q) (hvb q))
  have h₁ := radial_remainder_covariance T μ π ν hν h N H.remainderCOne A (A+1)
    W R E (spinNoise (b i)) ((b i)^(-M)) C (by linarith) (by linarith) hW hR
    hh hhb hNb (T.proj o) (T.proj o') hMass H'.testTransfer H.remainder
  have h₂ := radial_remainder_covariance T μ π ν hν u N' H'.remainderCOne 1 (A+1)
    W R E (spinNoise (b i)) ((b i)^(-M)) C zero_le_one (by linarith) hW hR
    hu hub hNb' (T.proj o') (T.proj o) hMass H.companionTransfer H'.remainder
  simp_rw [Tools.dist_symm T (T.proj o') (T.proj o)] at h₂
  have he₁ : (fun q => N (ambientConfig q)) = f-u := rfl
  have he₂ : (fun q => N' (ambientConfig q)) = h-v := rfl
  rw [he₁] at h₁
  rw [he₂] at h₂
  simp_rw [contracted_covariance_comm (π _) h (f-u)] at h₁
  have h := conditional_covariance_assemble μ π f h u v A (by linarith)
    hf hh hu hv (fun q => ⟨hfb q,hhb q,(hub q).trans hA,(hvb q).trans hA⟩)
    lead _ _ _ hlead h₁ h₂
  refine h.trans ?_
  have hs₁ : 0 ≤ spinNoise (b i)^4/(1+T.dist (T.proj o) (T.proj o'))^2 := by positivity
  have hs₂ : 0 ≤ (b i)^(-M) := Real.rpow_nonneg hb.le _
  have hC₁ : 0 ≤ W*R*C := by positivity
  have hC₂ : 0 ≤ 2*(A+1)*E := by positivity
  let s₁ := spinNoise (b i)^4/(1+T.dist (T.proj o) (T.proj o'))^2
  let τ := (b i)^(-M)
  let D := (Fintype.card (Fin 1 → Fin n) : ℝ)
  have h₀ : W*R*C*s₁+2*(A+1)*E*τ ≤ (W*R*C+2*(A+1)*E)*s := by
    change _ ≤ _*(s₁+τ)
    rw [add_mul,mul_add,mul_add]
    linarith only [mul_nonneg hC₁ hs₂,mul_nonneg hC₂ hs₁]
  calc
    _ = K*s+2*D*(W*R*C*s₁+2*(A+1)*E*τ) := by dsimp [s₁,τ,D]; ring
    _ ≤ K*s+2*D*((W*R*C+2*(A+1)*E)*s) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h₀ (by dsimp [D]; positivity)) _
    _ = _ := by dsimp [D,s,s₁,τ]; ring

end SigmaModel.SpinCovarianceProof

