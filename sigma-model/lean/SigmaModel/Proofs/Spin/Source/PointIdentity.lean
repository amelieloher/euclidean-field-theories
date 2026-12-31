module

public import SigmaModel.Proofs.Spin.Source.ProjectedPrediction
public import SigmaModel.Proofs.Spin.Source.FullOutputBounds
public import SigmaModel.Proofs.Spin.Contraction.ReadyPoint

/-!
# Realized scalar source identities
L3472–L3500. The scalar free-chart estimate applies to the continued
prediction and to its actual derivative on the full output window.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction

/-- Identify the scalar source and its prescribed derivative at the realized point. -/
theorem point_source_identity {L r n l : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hreg : P.grid.IsRegular A) (hY : P.Y.1 = P.grid.index P.o)
    {M D₀ T H E : ℝ} {k : ℕ} (B : P.Ready M D₀ T H E k)
    (U : In L r n → ℝ) (hU : ContDiff ℝ 1 U) (hUa : ∀ q, U (ambientConfig q) = P.D.action q)
    (p : S → ℝ) (q : (spinAux L r).Grp 0 → ℝ) (p' : S' → ℝ)
    (hread : ∀ z : Src L r n, spinLinear (n := n) l p (ambientConfig (P.q z)) =
      spinLinear l q (ambientConfig (spinChartReadAmbient P.pole (spinNoise P.D.b) P.D.σ z)))
    (Q : (S' → Amb n) → Tensor n l) (hQ : DifferentiableAt ℝ Q (ambientConfig P.V))
    (hQread : ∀ V, Q (ambientConfig V) = P.D.predictOn P.grid P.o P.Y (spinLinear l p) V)
    (L₁ : Tensor n l →L[ℝ] ℝ) (a : ℝ) (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u)
    (hhem : ∀ y, 0 < inner ℝ (P.pole : Amb n) (P.V y : Amb n))
    (hroom : ∀ y, ‖(spinNoise P.D.b)⁻¹ • spinProj P.pole (P.V y : Amb n)‖ < P.D.σ ^ 20) :
    let g := spinNoise P.D.b
    let F := fun z => L₁ (spinLinear (n := n) l q
      (fun x => spinChartReadAmbient P.pole g P.D.σ z x))
    let F' := fun z => L₁ (spinLinear (n := n) l p'
      (fun x => spinChartReadAmbient P.pole g P.D.σ z x))
    let H₀ := L₁ (harmonic l (P.pole : Amb n))
    let f := fun z => F z - H₀
    let df := fun z => fderiv ℝ F z (P.translated u)
    let s := P.score u
    let w := fullCoords P.pole g (ambientConfig P.V)
    let v := fullCoords P.pole g u
    let E := fun V => Q V - a • spinLinear l p' V
    L₁ (E (ambientConfig P.V)) = (∫ z, f z ∂P.law) - (a * F' w - H₀) ∧
    L₁ (fderiv ℝ E (ambientConfig P.V) u) =
      ((∫ z, df z ∂P.law) - ((∫ z, s z * f z ∂P.law) -
        (∫ z, s z ∂P.law) * (∫ z, f z ∂P.law))) - a * fderiv ℝ F' w v := by
  intro g F F' H₀ f df s w v E
  let G := spinLinear (n := n) l p
  let G' := spinLinear (n := n) l p'
  let G₀ := fun z => G (ambientConfig (P.q z))
  let dG := fun z => fderiv ℝ G (ambientConfig (P.q z)) (P.vel u z)
  let hG := spinLinear_smooth (n := n) (l := l) hn p
  let hG' := spinLinear_smooth (n := n) (l := l) hn p'
  obtain ⟨D, hD⟩ := B.jet
  obtain ⟨hprob, hsi, hGi, hdi, hcov, hQd⟩ := lifted_predict_derivative P A hn hreg
    (by linarith [B.strength]) (by linarith [B.sigma]) B.noise.ne' B.clip U hU hUa
    G hG Q hQ hQread u hu hY B.hemisphere B.coordsSmall B.covariancePos B.potentialSmooth
    B.coordsRoom hD
  let : IsProbabilityMeasure P.law := hprob
  have hQv := (hQread P.V).trans
    (lifted_predict_value P (by linarith [B.sigma]) B.noise.ne' B.clip
      (fun y => (B.hemisphere y).le) (fun y => (B.coordsSmall y).le) G)
  have hF : F = L₁ ∘ G₀ := by
    funext z
    exact congrArg L₁ (hread z).symm
  have hsmooth : ContDiff ℝ 1 G₀ := by
    have he : G₀ = fun z => spinLinear l q
        (ambientConfig (spinChartReadAmbient P.pole g P.D.σ z)) :=
      funext hread
    rw [he]
    exact (chart_source_bounded P.pole (by linarith [B.sigma]) B.clip _ (spinLinear_smooth hn q)).1
  have hdf : df = fun z => L₁ (dG z) := by
    funext z
    change fderiv ℝ F z (P.translated u) = _
    rw [hF, projected_readout_derivative G₀ (hsmooth.differentiable one_ne_zero)]
    congr 1
    exact source_derivative_readout P.pole (by linarith [B.sigma]) B.clip
      G hG P.inLabel z (P.translated u)
  have hf : f = fun z => L₁ (G₀ z) - H₀ := by
    funext z
    rw [show f z = F z - H₀ from rfl, hF]
    rfl
  have hscore : Measurable s :=
    (((B.potentialSmooth.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const).measurable
  have hVout := full_output_test_direction hn P.pole P.V u (fun y => (hu y).1) p' L₁
    (by linarith [B.sigma]) B.noise.ne' B.clip hhem hroom
  have hVout₁ : F' w = L₁ (G' (ambientConfig P.V)) := hVout.1
  have hVout₂ : fderiv ℝ F' w v = L₁ (fderiv ℝ G' (ambientConfig P.V) u) := hVout.2
  have hproj : L₁ (Q (ambientConfig P.V)) = (∫ z, f z ∂P.law) + H₀ := by
    rw [hQv, hf, integral_sub (L₁.integrable_comp hGi) (integrable_const H₀),
      integral_const, L₁.integral_comp_comm hGi]
    simp
  have hdproj : L₁ (fderiv ℝ Q (ambientConfig P.V) u) =
      (∫ z, df z ∂P.law) - ((∫ z, s z * f z ∂P.law) -
        (∫ z, s z ∂P.law) * (∫ z, f z ∂P.law)) := by
    rw [hQd, map_sub, ← L₁.integral_comp_comm hdi, hdf]
    have hcov' := projected_score_covariance P.law G₀ L₁ s H₀ g hGi hsi hscore
      (B.scoreSmall u hu) hcov
    simpa only [hf] using congrArg (fun t => (∫ z, L₁ (dG z) ∂P.law) - t) hcov'
  constructor
  · change L₁ (Q (ambientConfig P.V) - a • G' (ambientConfig P.V)) = _
    rw [map_sub, map_smul, smul_eq_mul, hproj, ← hVout₁]
    ring
  · change L₁ (fderiv ℝ (Q - a • G') (ambientConfig P.V) u) = _
    rw [fderiv_sub hQ ((hG'.differentiable one_ne_zero _).const_smul a),
      fderiv_const_smul (hG'.differentiable one_ne_zero _), sub_apply, smul_apply,
      map_sub, map_smul, smul_eq_mul, hdproj, ← hVout₂]

end SigmaModel.SpinSource
