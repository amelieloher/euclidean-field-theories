module

public import SigmaModel.Proofs.Spin.Covariance.LiftedMajorant
public import SigmaModel.Proofs.Spin.Covariance.CompanionDerivative
public import SigmaModel.Proofs.Spin.Prediction.PeriodTests

/-! L3704–L3707. The remainder of the actual prediction family has the
inverse-square derivative majorant on the actual torus. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinPredictionBounds MeasureTheory SpinContraction
open scoped ENNReal

/-- On the plateau, the prediction remainder equals the uncut remainder
whose seminorm is controlled by SpinPredictionTests. -/
theorem prediction_remainder_data {n k : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {j d : ℕ} {A : ℝ}
    (D : SpinPredictionData n 1 g b k) (ht : SpinPredictionTests C B j A d D)
    (m : ℕ) (hm : m ≤ j-k) (x : Lattice) (hn : 2 ≤ n) (hb : 1 < b (k+m)) :
    let S := spinPredWindow g b k m x
    let o : S := ⟨ancestor g k x m,spinWindow_centre _ _⟩
    let F := D.test m x
    let G := spinPredLinear 1 g C b k m x o
    let N := F-G
    SpinCOne N ∧ ∃ R,
      SpinTestNear (b (k+m)) R ∧ SpinTensorEquivariant R ∧
      spinSemi o (b (k+m)) 1 6 R ≤ ENNReal.ofReal (A*spinNoise (b (k+m))^3) ∧
      (∀ q : Config S n, spinGood (b (k+m)) 1 q → N (ambientConfig q) = R (ambientConfig q)) ∧
      ∀ q y, spinSiteDeriv N q y ≤
        ENNReal.ofReal (A*spinNoise (b (k+m))^2*(1+Real.log (B (k+m)))^d) := by
  intro S o F G N
  have H := ht m hm x
  obtain ⟨U,hU,hF,hmem⟩ := H.2.2.2.1
  have hGc : ContDiff ℝ 1 G := spinLinear_smooth hn _
  refine ⟨⟨U,hU,hF.sub hGc.contDiffOn,hmem⟩,?_⟩
  obtain ⟨R,hR,heq,hFR,hsemi,_⟩ := H.2.2.2.2.2.2.1 o rfl
  refine ⟨R,hR,heq.2,hsemi,?_,fun q y => (H.2.2.2.2.2.2.2 q).2 y |>.2 o rfl⟩
  intro q hq
  have h₃ : spinGood (b (k+m)) 3 q := fun e he => (hq e he).trans (by
    have hg := noise_pos (by linarith : 0 < b (k+m))
    nlinarith [mul_nonneg hg.le (sq_nonneg (Real.log (b (k+m))))])
  have hcut : spinChordCutoff (descendingCutoff 1 2) (b (k+m)) (ambientConfig q) = 1 := by
    unfold spinChordCutoff
    apply Finset.prod_eq_one
    intro e he
    have hpos : 0 < spinNoise (b (k+m))*Real.log (b (k+m))^2 :=
      mul_pos (noise_pos (by linarith)) (sq_pos_of_pos (Real.log_pos hb))
    have hh : ‖(q e.2 : Amb n)-q e.1‖ /
      (spinNoise (b (k+m))*Real.log (b (k+m))^2) ≤ 1 :=
      (div_le_iff₀ hpos).2 (by simpa using hq e he)
    change 1-Real.smoothTransition ((‖(q e.2 : Amb n)-q e.1‖ /
      (spinNoise (b (k+m))*Real.log (b (k+m))^2)-1)/(2-1)) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num; linarith),sub_zero]
  change D.test m x (ambientConfig q)-spinPredLinear 1 g C b k m x o (ambientConfig q) = _
  rw [hFR q h₃,hcut,one_smul]
  abel

/-- The first absolute remainder moment on a lifted marginal, from the
actual prediction moment hypothesis. -/
theorem lifted_remainder_value {G E : Type} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup E] {n : ℕ} {S : Finset Lattice}
    (T : Periods G) (μ : Measure (Config G n)) [IsProbabilityMeasure μ]
    (f : Config S n → E) (hf : StronglyMeasurable f) (A : ℝ) (hA : 0 ≤ A)
    (hLp : SpinLpLe μ 2 (fun q => f (spinRestrict T S q)) A) :
    Integrable (fun q => ‖f q‖) (μ.map (spinRestrict T S)) ∧
      (∫ q, ‖f q‖ ∂μ.map (spinRestrict T S)) ≤ A := by
  let ν := μ.map (spinRestrict T S)
  have hmp := lift_measurePreserving T S μ
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmp.measurable.aemeasurable).2 inferInstance
  have h : eLpNorm (f ∘ spinRestrict T S) 2 μ ≤ ENNReal.ofReal A := hLp.2
  rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp] at h
  have h₁ : eLpNorm f 1 ν ≤ ENNReal.ofReal A :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans h
  have h₂ : SpinLpLe ν 1 (fun q => ‖f q‖) A :=
    ⟨hf.norm,by simpa only [ENNReal.coe_one,eLpNorm_norm _ hf.aestronglyMeasurable] using h₁⟩
  obtain ⟨hi,hb⟩ := lp_one_integral ν _ A hA h₂
  exact ⟨hi,by simpa only [abs_of_nonneg (norm_nonneg _)] using hb⟩

end SigmaModel.SpinCovarianceProof
