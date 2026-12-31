module

public import SigmaModel.Proofs.Spin.Covariance.PredictionRemainder
public import SigmaModel.Proofs.Spin.Covariance.SpatialThresholds

/-! L3704–L3707. The local prediction remainder satisfies the integrated
derivative estimate on the true input marginal. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinPredictionBounds SpinErrorFieldsBounds
open scoped ENNReal

open Classical in
/-- The moment and cutoff estimates apply to the actual remainder of a
prediction family, and lift to the original torus. -/
theorem level_remainder_majorant {n k : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {j d : ℕ} {A : ℝ}
    (D : SpinPredictionData n 1 g b k) (ht : SpinPredictionTests C B j A d D)
    (β M : ℝ) (X : TorusChain) (hmom : SpinPredictionMoments C B j β 2 M A X D)
    (m : ℕ) (hm : m ≤ j-k) (x : Lattice) (hn : 2 ≤ n)
    (hb : 1 < b (k+m)) (A' T₀ : ℝ) (hA' : 0 ≤ A') (hA : A ≤ A') (hT : 0 ≤ T₀) :
    let i := k+m
    let T := X.per i
    let S := spinPredWindow g b k m x
    let o : S := ⟨ancestor g k x m,spinWindow_centre _ _⟩
    let μ := X.locMarginal (n := n) g b β i
    let ν := μ.map (spinRestrict T S)
    let F := D.test m x
    let G := spinPredLinear 1 g C b k m x o
    let N := F-G
    IsProbabilityMeasure μ →
    Set.InjOn T.proj S → 0 ≤ 1+Real.log (B i) →
    Integrable (fun q => (spinSize o (b i) 1 q).toReal^6) ν →
    (∫ q, (spinSize o (b i) 1 q).toReal^6 ∂ν) ≤ T₀ →
    (∀ y : S, (1+Real.log (B i))^d*(ν {q | ¬ spinGood (b i) (1/2) q}).toReal ≤
      (1+euclNorm (y.1-o.1))⁻¹^2) →
    SpinCOne (fun v => N (fun y => v (T.proj y.1))) ∧
    Nonempty (DerivativeMajorant μ (fun v => N (fun y => v (T.proj y.1)))
      (fun y => ((4*A'*T₀+(Fintype.card (Fin 1 → Fin n) : ℝ)^2*A'+A')*
        spinNoise (b i)^2)/(1+T.dist (T.proj o.1) y)^2)) := by
  intro i T S o μ ν F G N hμ hinj hσ hsize hsizei htail
  classical
  have hnoise : 0 ≤ spinNoise (b (k+m)) := (noise_pos (by linarith)).le
  have hnoise' : 0 ≤ spinNoise (b i) := hnoise
  let : IsProbabilityMeasure μ := hμ
  have hmp := lift_measurePreserving T S μ
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmp.measurable.aemeasurable).2 inferInstance
  obtain ⟨hN,R,hR,heq,hsemi,hval,hglob⟩ := prediction_remainder_data D ht m hm x hn hb
  have hs : spinSemi o (b i) 1 6 R ≤ ENNReal.ofReal (A'*spinNoise (b i)^3) :=
    hsemi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA (by positivity)))
  have hglob' : ∀ q y, spinSiteDeriv N q y ≤
      ENNReal.ofReal (A'*spinNoise (b i)^2*(1+Real.log (B i))^d) := fun q y =>
    (hglob q y).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hNlp := ((hmom m hm x).2.2.1 o rfl).1
  have hLp : SpinLpLe μ 2 (fun q => N (ambientConfig (spinRestrict T S q)))
      (A'*spinNoise (b i)^3) := ⟨hNlp.1,hNlp.2.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩
  obtain ⟨hi,hI⟩ := lifted_remainder_value T μ (fun q => N (ambientConfig q))
    (continuous_config hN).stronglyMeasurable _ (by positivity) hLp
  obtain ⟨d',hd₀,hd,hdi,hdB⟩ := remainder_derivative_majorant ν o (b i)
    (1+Real.log (B i)) A' T₀ hb hσ hA' hT d N R hN hR heq hs hval hglob'
    hsize hsizei hi hI htail
  let K := (4*A'*T₀+(Fintype.card (Fin 1 → Fin n) : ℝ)^2*A'+A')*spinNoise (b i)^2
  let H : DerivativeMajorant ν N (fun y => K/(1+euclNorm (y.1-o.1))^2) :=
    ⟨d',hd₀,hd,hdi,hdB⟩
  exact ⟨restrict_cOne (fun y => T.proj y.1) N hN,
    lifted_derivative_majorant T μ o N hN K (by dsimp [K]; positivity) hinj H⟩

end SigmaModel.SpinCovarianceProof
