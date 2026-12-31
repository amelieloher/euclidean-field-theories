module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.Bounds.VertexVariation
import Phi44Eps.Proofs.S1112.Bounds.Vertex
import Phi44Eps.Proofs.S1112.Bounds.VertexDilation
public import Phi44Eps.Proofs.S1112.Bounds.JumpWeights
public import Phi44Eps.Proofs.S1112.Bounds.VertexWeights
import Phi44Eps.Proofs.S1112.Bounds.StarForcing
import Phi44Eps.Proofs.S1112.Bounds.WeightedAbsorb
import Phi44Eps.Proofs.S1112.Bounds.JumpMoments
import Phi44Eps.Proofs.S1112.Bounds.PairWeights
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S9.Derivatives.Sites

/-!
# Uniform second-order pair weights of the vertex defect

Paper lines 4482–4492. The preliminary moments are finite by the
close-points and moment estimates. Absorb the jump contribution using the
uniformly positive gap between its mass and the scaling exponent.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

public theorem pairSquare_le_weight (z : Fin 4 → Space) : pairSquare z ≤ vertexWeight z := by
  refine le_self_add.trans' ?_
  rw [pairSquare, squareWeight, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Derivatives.norm_sub_le_configDiam z 0 1, Metric.diam_nonneg (s := Set.range z), norm_nonneg (z 0 - z 1)])

public theorem pairInverse_le_weight (z : Fin 4 → Space) : pairInverse z ≤ vertexWeight z := le_add_self

private theorem defect_pair_finite {ε : ℝ} [IsFiniteMeasure (fixedCutCov ε 1)] [IsFiniteMeasure (fixedCutShape ε 2 1)]
    {M A : ℝ≥0∞} (hM : M ≠ ∞) (hA : A ≠ ∞)
    (hP : ∫⁻ x, spatialMoment x ∂fixedCutCov ε 1 ≤ M)
    (hV : ∫⁻ z, vertexWeight z ∂fixedCutShape ε 2 1 ≤ M)
    {β : ℝ} (hβ : 0 < β) (hclose : ∀ y : Space, y ≠ 0 → ∫⁻ x, inverseSquare (x - y) ∂fixedCutCov ε 1 ≤ A * (1 + inversePower β y))
    (hweak : ∀ y : Space, y ≠ 0 → ∫⁻ x, inversePower β (x - y) ∂fixedCutCov ε 1 ≤ A) :
    (∫⁻ z, pairSquare z ∂(vertexDefect ε 1).variation) ≠ ∞ ∧ (∫⁻ z, pairInverse z ∂(vertexDefect ε 1).variation) ≠ ∞ := by
  let P := fixedCutCov ε 1
  let c := ENNReal.ofReal (6 * fixedCoupling ε)
  have hStar : IsFiniteMeasure (fixedCutStar ε 1) := by unfold fixedCutStar starConfig; infer_instance
  have : IsFiniteMeasure (c • fixedCutStar ε 1) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hv : (vertexDefect ε 1).variation ≤ fixedCutShape ε 2 1 + c • fixedCutStar ε 1 := by
    rw [vertexDefect, Real.one_rpow, mul_one, signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
    exact VectorMeasure.variation_sub_le.trans_eq (by rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure])
  have hPβ : ∫⁻ x, inversePower β x ∂P ≤ A := inversePower_at_origin P hweak
  have hPne := ae_ne_zero_of_inversePower hβ P (ne_top_of_le_ne_top hA hPβ)
  have hPP := pair_inverse_bound P P hPne hclose
  have hPPf : (∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod P) ≠ ∞ := ne_top_of_le_ne_top (by have := ne_top_of_le_ne_top hA hPβ; finiteness) hPP
  have hs : ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂fixedCutStar ε 1 ≤ 16 * M ^ 4 := by
    simpa only [fixedCutStar, Fin.prod_const] using star_polynomial_bound (fun _ => P) (fun _ => M) (fun _ => hP)
  have hs' : (∫⁻ z, pairInverse z ∂fixedCutStar ε 1) ≠ ∞ := by
    change (∫⁻ z, inverseSquare (z 0 - z 1) ∂starConfig (fun _ : Fin 4 => P)) ≠ ∞
    rw [star_inverse_eq]
    finiteness
  have hW : (∫⁻ z, vertexWeight z ∂fixedCutStar ε 1) ≠ ∞ := by
    rw [vertexWeight_integral]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (by finiteness) hs, hs'⟩
  have hW' : (∫⁻ z, vertexWeight z ∂(vertexDefect ε 1).variation) ≠ ∞ := by
    refine ne_top_of_le_ne_top (show (∫⁻ z, vertexWeight z ∂fixedCutShape ε 2 1) + c * (∫⁻ z, vertexWeight z ∂fixedCutStar ε 1) ≠ ∞ by have := ne_top_of_le_ne_top hM hV; dsimp [c]; finiteness) ?_
    refine (lintegral_mono' hv le_rfl).trans_eq ?_
    rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  exact ⟨ne_top_of_le_ne_top hW' (lintegral_mono pairSquare_le_weight), ne_top_of_le_ne_top hW' (lintegral_mono pairInverse_le_weight)⟩

/-- The uniform estimate of Step 2, paper lines 4482–4492, including the mass. -/
public theorem vertexDefect_pair_bound (h1 : Phi44Eps.CloseTwoPoints.Stmt) (h2 : Phi44Eps.SpreadLossOfMemory.Stmt) (h3 : Phi44Eps.CutoffCovarianceFlow.Stmt) (h4 : Phi44Eps.ShiftedCovariance.partMass.Stmt) (h5 : Phi44Eps.ShiftedCovariance.partClose.Stmt) (h6 : Phi44Eps.SpreadLawTransform.Stmt) (h7 : Phi44Eps.FixedShapeLeading.Stmt) (h8 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) (h9 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h10 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h11 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (h12 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∫⁻ z, (ENNReal.ofReal (1 + ‖z 0 - z 1‖ ^ 2) + (‖z 0 - z 1‖ₑ ^ 2)⁻¹) ∂(vertexDefect ε 1).variation ≤ ENNReal.ofReal (C * ε ^ 2) := by
  obtain ⟨Cr, er, her, HR⟩ := vertexDefect_variation_bound h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨Cs, es, hes, HS⟩ := vertexForcingBound_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨C1, e1, he1, H1⟩ := h1
  obtain ⟨C5, e5, he5, H5⟩ := h5
  obtain ⟨C9, e9, he9, H9⟩ := h9
  obtain ⟨C10, e10, he10, H10⟩ := h10
  obtain ⟨e11, he11, H11⟩ := h11
  obtain ⟨_, _, D', hD'⟩ := InsertionMass.exists_cutMass_bounds (R₀ := 1) le_rfl
  let k := 2 * Real.pi ^ 2 / 9
  let M := ENNReal.ofReal C10 + ENNReal.ofReal C1 + 1
  let A := ENNReal.ofReal |C5|
  let D := ENNReal.ofReal (2 * |D'|)
  let T := ∫⁻ x, squareWeight x ∂(volume.withDensity fun x => ENNReal.ofReal (FreeField.heat 1 x))
  let I := ∫⁻ x in Metric.ball (0 : Space) 1, inverseSquare x
  let J := D * M + D * T * M
  let B := D * ENNReal.ofReal ((4 * Real.pi) ^ (-(3 / 2 : ℝ))) * M * I + D * M
  let V := ENNReal.ofReal Cr
  let W := ENNReal.ofReal Cs
  let K := V + 2 * (4 * J * V + W) + 2 * (2 * B * V + W)
  have hMt : M ≠ ∞ := by dsimp [M]; finiteness
  have hAt : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hDt : D ≠ ∞ := ENNReal.ofReal_ne_top
  have hTt : T ≠ ∞ := heat_square_ne_top
  have hIt : I ≠ ∞ := inverseSquare_ball_finite
  have hJt : J ≠ ∞ := by dsimp [J]; finiteness
  have hBt : B ≠ ∞ := by dsimp [B]; finiteness
  have hVt : V ≠ ∞ := ENNReal.ofReal_ne_top
  have hWt : W ≠ ∞ := ENNReal.ofReal_ne_top
  have hKt : K ≠ ∞ := by dsimp [K]; finiteness
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨K.toReal, min (min er es) (min (min e1 e5) (min (min e9 e10) (min e11 (min (1 / 5) (min (k / (|C9| + 1)) (1 / (2 * (1 + 8 * |C9|)))))))), by positivity, ?_⟩
  intro ε he hel
  simp only [lt_min_iff] at hel
  obtain ⟨⟨hr, hs⟩, ⟨hh1, hh5⟩, ⟨hh9, hh10⟩, hh11, he1', hgsmall, hbsmall⟩ := hel
  have he' : ε < 1 := by linarith
  obtain ⟨hy, hy', hg, hprob, hshape, hmass⟩ := H9 ε he hh9
  change |fixedCoupling ε - k * ε| ≤ C9 * ε ^ 2 at hg
  have hg0 : 0 ≤ fixedCoupling ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < |C9| + 1)).mp hgsmall
    nlinarith only [(abs_le.mp hg).1, mul_le_mul_of_nonneg_right (le_abs_self C9) (sq_nonneg ε), mul_lt_mul_of_pos_right h he, sq_nonneg ε]
  have hχ : 0 ≤ fixedScaledChi ε := div_nonneg (zero_le_one.trans hy) (FreeField.cutMass_pos he' one_pos).le
  have hV2 : IsFiniteMeasure (fixedCutShape ε 2 1) := ⟨by rw [(hmass 1 one_pos).2]; exact ENNReal.ofReal_lt_top⟩
  have hV3 : IsFiniteMeasure (fixedCutShape ε 3 1) := by
    have := hshape 3 (by norm_num)
    exact ⟨by rw [fixedCutShape, Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hPfin : IsFiniteMeasure (fixedCutCov ε 1) := ⟨by rw [(hmass 1 one_pos).1]; exact ENNReal.ofReal_lt_top⟩
  let p := 4 * alphaExp ε - ε
  let a := alphaExp ε * fixedMass ε
  let β := 2 - alphaExp ε
  let E := ENNReal.ofReal (ε ^ 2)
  have hEt : E ≠ ∞ := ENNReal.ofReal_ne_top
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hα2 : alphaExp ε ≤ 2 := by unfold alphaExp; linarith
  have ha : 0 ≤ a := mul_nonneg hα (zero_le_one.trans hy)
  have hp : 2 < p := by dsimp [p, alphaExp]; linarith
  have hβ : 0 < β := by dsimp [β, alphaExp]; linarith
  have hb : 1 / 2 ≤ p - (4 * a - 1) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (1 + 8 * |C9|))).mp hbsmall
    have h' : fixedMass ε - 1 ≤ |C9| * ε := by linarith [mul_le_mul_of_nonneg_right (le_abs_self C9) he.le]
    have h'' := mul_le_mul hα2 h' (show 0 ≤ fixedMass ε - 1 by linarith) (by norm_num : 0 ≤ (2 : ℝ))
    dsimp [p, a]
    nlinarith only [h, h'']
  have hg₁ : 1 / 2 ≤ p + 2 - 4 * a := by linarith
  have hg₂ : 1 / 2 ≤ p - 2 - 2 * a := by
    have hae : alphaExp ε * (fixedMass ε - 1) ≥ 0 := mul_nonneg hα (by linarith)
    dsimp [p, a] at hb ⊢
    have hαe : 2 * alphaExp ε = 3 + ε := by unfold alphaExp; ring
    nlinarith only [hb, hae, hαe, he]
  let P := fixedCutCov ε 1
  let N := (cutDensityMeasure ε 1).conv P
  let R := vertexDefect ε 1
  let S := vertexForcing ε 1
  have hQfin : IsFiniteMeasure (cutDensityMeasure ε 1) := ⟨by rw [jump_cutDensity_mass he.le he' one_pos]; exact ENNReal.ofReal_lt_top⟩
  have hNfin : IsFiniteMeasure N := by unfold N Measure.conv; infer_instance
  obtain ⟨hflow, hSweight⟩ := HS ε he hs
  have hSy := H11 ε he hh11 1 one_pos
  have hN := convolution_even (jump_cutDensity_even ε 1) hSy.1
  have hR_even := vertexDefect_even hSy.1 (hSy.2 2 (by norm_num)).1
  have hR_pin := vertexDefect_pinned (hSy.2 2 (by norm_num)).2.1
  have hPweight : ∫⁻ x, spatialMoment x ∂P ≤ M := (H10 ε he hh10).1.trans (by dsimp [M]; exact le_self_add.trans le_self_add)
  have hVweight : ∫⁻ z, vertexWeight z ∂fixedCutShape ε 2 1 ≤ M := by
    rw [vertexWeight_integral]
    have ha1 : ENNReal.ofReal (C10 * ε) ≤ ENNReal.ofReal C10 := by rw [ENNReal.ofReal_mul' he.le]; exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr he'.le)
    have ha2 : ENNReal.ofReal (C1 * ε) ≤ ENNReal.ofReal C1 := by rw [ENNReal.ofReal_mul' he.le]; exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr he'.le)
    exact (add_le_add (((H10 ε he hh10).2 2 (Or.inl rfl)).trans (by simpa only [Nat.reduceSub, pow_one] using ha1)) ((H1 ε he hh1).1.trans ha2)).trans le_self_add
  have hPclose (y : Space) (hy0 : y ≠ 0) : ∫⁻ x, inverseSquare (x - y) ∂P ≤ A * (1 + inversePower β y) := by
    refine ((H5 ε he hh5).1 P (Or.inl rfl) y hy0).1.trans ?_
    have hh : ENNReal.ofReal (C5 * (1 + ‖y‖ ^ (alphaExp ε - 2))) ≤ ENNReal.ofReal (|C5| * (1 + ‖y‖ ^ (alphaExp ε - 2))) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine hh.trans_eq ?_
    rw [show alphaExp ε - 2 = -β by dsimp [β]; ring, close_bound_power (abs_nonneg C5) y hy0]
  have hPweak (y : Space) (hy0 : y ≠ 0) : ∫⁻ x, inversePower β (x - y) ∂P ≤ A := by
    simp only [inversePower, ENNReal.rpow_neg]
    exact ((H5 ε he hh5).1 P (Or.inl rfl) y hy0).2.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  obtain ⟨hf₁, hf₂⟩ := defect_pair_finite hMt hAt hPweight hVweight hβ hPclose hPweak
  have hD : ENNReal.ofReal (alphaExp ε * cutMass ε 1) ≤ D := ENNReal.ofReal_le_ofReal (mul_le_mul hα2 ((hD' ε ⟨he.le, he1'.le⟩).2.trans (le_abs_self _)) (FreeField.cutMass_pos he' one_pos).le (by norm_num))
  obtain ⟨hNm, hN₂, hNi⟩ := unit_jump_bounds he.le he' P hSy.1 hPweight hD
  have hNa : N univ = ENNReal.ofReal a := by
    rw [hNm, show P univ = ENNReal.ofReal (fixedMass ε / cutMass ε 1) from (hmass 1 one_pos).1, ← ENNReal.ofReal_mul (mul_nonneg hα (FreeField.cutMass_pos he' one_pos).le)]
    congr 1
    dsimp [a]
    field_simp [(FreeField.cutMass_pos he' one_pos).ne']
  have hRmass : R.variation univ ≤ V * E := by rw [← ENNReal.ofReal_mul' (sq_nonneg ε)]; exact HR ε he hr
  have hS₂ : ∫⁻ z, pairSquare z ∂S.variation ≤ W * E := by rw [← ENNReal.ofReal_mul' (sq_nonneg ε)]; exact (lintegral_mono pairSquare_le_weight).trans hSweight
  have hSi : ∫⁻ z, pairInverse z ∂S.variation ≤ W * E := by rw [← ENNReal.ofReal_mul' (sq_nonneg ε)]; exact (lintegral_mono pairInverse_le_weight).trans hSweight
  have hF := vertex_integrated_fourier (show 1 < p by linarith) he.le he' hχ hSy.1 (fun t ht => vertexDefect_scale ε ht hχ hg0) (fun t ht => vertexForcing_scale ε ht he.le he' hχ hg0) (fun t ht => (hflow t ht).2)
  obtain ⟨hplus, hminus⟩ := vertex_pair_absorb (show 1 ≤ p by linarith) ha hp hg₁ hg₂ R S N hN hNa hR_even hR_pin hF hf₁ hf₂ hJt hBt (by finiteness) (by finiteness) hN₂ hNi hRmass hS₂ hSi
  have hme : Measurable (fun z : Fin 4 → Space => ENNReal.ofReal (1 + ‖z 0 - z 1‖ ^ 2)) := by fun_prop
  change (∫⁻ z, (ENNReal.ofReal (1 + ‖z 0 - z 1‖ ^ 2) + pairInverse z) ∂R.variation) ≤ ENNReal.ofReal (K.toReal * ε ^ 2)
  rw [lintegral_add_left hme, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKt]
  have hh (z : Fin 4 → Space) : ENNReal.ofReal (1 + ‖z 0 - z 1‖ ^ 2) = 1 + pairSquare z := by rw [pairSquare, squareWeight, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
  simp_rw [hh]
  rw [lintegral_add_left measurable_const, lintegral_one]
  refine (add_le_add (add_le_add hRmass hplus) hminus).trans_eq ?_
  change _ = K * E
  dsimp [K]
  ring

end Phi44Eps.Proofs.Bounds
