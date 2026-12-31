module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.Bounds.VertexPair
import Phi44Eps.Proofs.S1112.Bounds.VertexDilation
import Phi44Eps.Proofs.S1112.Bounds.VertexAlgebra
import Phi44Eps.Proofs.S1112.Bounds.CovWeights
import Phi44Eps.Proofs.S1112.Bounds.CovDilation
import Phi44Eps.Proofs.S1112.Bounds.CovFourierWeight
import Phi44Eps.Proofs.S1112.Bounds.ShiftDilation
import Phi44Eps.Proofs.S1112.Bounds.TraceDilation
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S10.Compare.Profile
import Phi44Eps.Proofs.S10.Compare.Laws
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# The covariance forcing is of second order

Paper lines 4494–4499. The weighted trace of the vertex remainder is
convolved with the shift factor twice. Subtract the mass correction,
then dilate the two moments and apply the cosine bound.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

open Bounds

private theorem weight_square_le (μ : SignedMeasure Space) : ∫⁻ x, squareWeight x ∂μ.variation ≤ covWeight μ := by
  refine lintegral_mono fun x => ?_
  rw [squareWeight, spatialMoment, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans le_self_add

private theorem weight_inverse_le (μ : SignedMeasure Space) : ∫⁻ x, inverseSquare x ∂μ.variation ≤ covWeight μ := lintegral_mono fun _ => le_add_self

private theorem factor_bound {ε : ℝ} {D V : ℝ≥0∞} (hd : 0 < cutMass ε 1)
    (hν : shiftedCov ε 1 univ = (cutMass ε 1)⁻¹) (hD : ENNReal.ofReal (cutMass ε 1) ≤ D)
    (hV : covWeight (vertexTrace ε 1) ≤ V) : ENNReal.ofReal |massFactor ε 1| ≤ D ^ 2 * V := by
  have hden : signedConv (shiftedCov ε 1) (shiftedCov ε 1) univ = (cutMass ε 1)⁻¹ ^ 2 := by rw [Compare.mass_conv, hν, pow_two]
  rw [massFactor, hden, abs_div, abs_of_nonneg (sq_nonneg ((cutMass ε 1)⁻¹)), div_eq_mul_inv, inv_pow, inv_inv, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow hd.le]
  have hh : ENNReal.ofReal |vertexTrace ε 1 univ| ≤ V := (by rw [← Real.enorm_eq_ofReal_abs]; exact (VectorMeasure.enorm_measure_le_variation _ _).trans ((covWeight_mass _).trans hV))
  exact (mul_le_mul' hh (pow_le_pow_left' hD 2)).trans_eq (mul_comm _ _)

/-- The uniform weighted bounds for `ℛ₁` and `θ_r`, Steps 1–3 of Proposition 12.4. -/
public theorem covarianceForcingBound_of (h1 : Phi44Eps.CloseTwoPoints.Stmt) (h2 : Phi44Eps.SpreadLossOfMemory.Stmt) (h3 : Phi44Eps.CutoffCovarianceFlow.Stmt) (h4 : Phi44Eps.ShiftedCovariance.partMass.Stmt) (h5 : Phi44Eps.ShiftedCovariance.partClose.Stmt) (h6 : Phi44Eps.SpreadLawTransform.Stmt) (h7 : Phi44Eps.FixedShapeLeading.Stmt) (h8 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) (h9 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h10 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h11 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (h12 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt) : Phi44Eps.CovarianceForcingBound.Stmt := by
  obtain ⟨Cr, er, her, HR⟩ := vertexDefect_pair_bound h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨e3, he3, H3⟩ := h3
  obtain ⟨C4, e4, he4, H4⟩ := h4
  obtain ⟨C5, e5, he5, H5⟩ := h5
  obtain ⟨C9, e9, he9, H9⟩ := h9
  obtain ⟨e11, he11, H11⟩ := h11
  obtain ⟨_, _, D', hD'⟩ := InsertionMass.exists_cutMass_bounds (R₀ := 1) le_rfl
  let k := 2 * Real.pi ^ 2 / 9
  let M := ENNReal.ofReal C5
  let A := ENNReal.ofReal |C5|
  let D := ENNReal.ofReal |D'|
  let U := ENNReal.ofReal (|C4| * |D'|)
  let Q := 2 * |D'| * (4 * Real.pi) ^ (-(3 / 2) : ℝ)
  let W := ENNReal.ofReal Cr
  let T := ENNReal.ofReal Q * W
  let F := 1 + U * (2 * M + 2 * A)
  let V := F * (F * T)
  let Z := 2 * M ^ 2 + A * (M + A)
  let C := W + V + D ^ 2 * V * Z
  have hMt : M ≠ ∞ := ENNReal.ofReal_ne_top
  have hAt : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hDt : D ≠ ∞ := ENNReal.ofReal_ne_top
  have hUt : U ≠ ∞ := ENNReal.ofReal_ne_top
  have hWt : W ≠ ∞ := ENNReal.ofReal_ne_top
  have hTt : T ≠ ∞ := by dsimp [T]; finiteness
  have hFt : F ≠ ∞ := by dsimp [F]; finiteness
  have hVt : V ≠ ∞ := by dsimp [V]; finiteness
  have hZt : Z ≠ ∞ := by dsimp [Z]; finiteness
  have hCt : C ≠ ∞ := by dsimp [C]; finiteness
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨C.toReal, min (min er e3) (min (min e4 e5) (min (min e9 e11) (min (1 / 5) (k / (|C9| + 1))))), by positivity, ?_⟩
  intro ε he hel
  simp only [lt_min_iff] at hel
  obtain ⟨⟨hr, hh3⟩, ⟨hh4, hh5⟩, ⟨hh9, hh11⟩, he1, hgsmall⟩ := hel
  have he' : ε < 1 := by linarith
  obtain ⟨hy, hy', hg, hprob, hshape, hmass⟩ := H9 ε he hh9
  change |fixedCoupling ε - k * ε| ≤ C9 * ε ^ 2 at hg
  have hg0 : 0 ≤ fixedCoupling ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < |C9| + 1)).mp hgsmall
    nlinarith only [(abs_le.mp hg).1, mul_le_mul_of_nonneg_right (le_abs_self C9) (sq_nonneg ε), mul_lt_mul_of_pos_right h he, sq_nonneg ε]
  have hχ : 0 ≤ fixedScaledChi ε := div_nonneg (zero_le_one.trans hy) (FreeField.cutMass_pos he' one_pos).le
  let ν := shiftedCov ε 1
  let R := vertexDefect ε 1
  let S := signedPairTrace ε 1 R
  let f := cutoffShiftFactor ε 1
  let β := 2 - alphaExp ε
  let E := ENNReal.ofReal (ε ^ 2)
  have hEt : E ≠ ∞ := ENNReal.ofReal_ne_top
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hα2 : alphaExp ε ≤ 2 := by unfold alphaExp; linarith
  have hβ : 0 < β := by dsimp [β, alphaExp]; linarith
  have hβ' : β ≤ 2 := by dsimp [β, alphaExp]; linarith
  have hQα (r : ℝ) (hr : 0 < r) := mul_nonneg hα (FreeField.cutMass_pos he' hr).le
  have hD : cutMass ε 1 ≤ |D'| := (hD' ε ⟨he.le, he1.le⟩).2.trans (le_abs_self _)
  have hQ (x : Space) : cutDensity ε 1 x ≤ Q := by
    refine (cutDensity_upper (hQα 1 one_pos) x).trans ?_
    simp only [cutDensity, spaceHeatKernel, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, neg_zero, Real.exp_zero, one_pow, mul_one, Q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hα2 hD (FreeField.cutMass_pos he' one_pos).le (by norm_num)) (Real.rpow_nonneg (by positivity) _)
  have hRbound := HR ε he hr
  have hRbound' : ∫⁻ z, (ENNReal.ofReal (1 + ‖z 0 - z 1‖ ^ 2) + (‖z 0 - z 1‖ₑ ^ 2)⁻¹) ∂R.variation ≤ W * E := by rw [← ENNReal.ofReal_mul' (sq_nonneg ε)]; exact hRbound
  have hS : covWeight S ≤ T * E := (signedPairTrace_weight_bound (hQα 1 one_pos) hQ R).trans ((mul_le_mul' le_rfl hRbound').trans_eq (by dsimp [T]; ring))
  have hνs : ∫⁻ x, spatialMoment x ∂ν.variation ≤ M := (H5 ε he hh5).2
  have hclose (y : Space) (hy0 : y ≠ 0) : ∫⁻ x, inverseSquare (x - y) ∂ν.variation ≤ A * (1 + inversePower β y) := by
    refine ((H5 ε he hh5).1 ν.variation (Or.inr rfl) y hy0).1.trans ?_
    have hh : ENNReal.ofReal (C5 * (1 + ‖y‖ ^ (alphaExp ε - 2))) ≤ ENNReal.ofReal (|C5| * (1 + ‖y‖ ^ (alphaExp ε - 2))) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine hh.trans_eq ?_
    rw [show alphaExp ε - 2 = -β by dsimp [β]; ring, close_bound_power (abs_nonneg C5) y hy0]
  have hweak (y : Space) (hy0 : y ≠ 0) : ∫⁻ x, inversePower β (x - y) ∂ν.variation ≤ A := by
    simp only [inversePower, ENNReal.rpow_neg]
    exact ((H5 ε he hh5).1 ν.variation (Or.inr rfl) y hy0).2.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  obtain ⟨hu₁, hu₂, hseries, _, hνmass, _, _, _⟩ := H4 ε he hh4 1 one_pos
  have hu : ENNReal.ofReal |massShift ε 1| ≤ U := by
    rw [abs_of_nonpos hu₂]
    refine ENNReal.ofReal_le_ofReal ?_
    have hh : -massShift ε 1 ≤ C4 * ε * cutMass ε 1 := by linarith only [hu₁]
    calc _ ≤ C4 * ε * cutMass ε 1 := hh
      _ ≤ |C4| * 1 * |D'| := mul_le_mul (mul_le_mul (le_abs_self C4) he'.le he.le (abs_nonneg _)) hD (FreeField.cutMass_pos he' one_pos).le (by positivity)
      _ = _ := by simp
  have hF1 : covWeight (signedConv S f) ≤ F * (T * E) := shift_conv_weight S ν _ hβ.le hβ' (by finiteness) hS hu hνs hclose
  have hF2 : covWeight (signedConv (signedConv S f) f) ≤ F * (F * (T * E)) := shift_conv_weight (signedConv S f) ν _ hβ.le hβ' (by finiteness) hF1 hu hνs hclose
  have hTrace : covWeight (vertexTrace ε 1) ≤ V * E := by
    change covWeight (signedConv (signedConv f f) S) ≤ _
    rw [LatticeOps.signedConv_comm (signedConv f f) S, ← LatticeOps.signedConv_assoc]
    exact hF2.trans_eq (by dsimp [V]; ring)
  have hFactor := factor_bound (FreeField.cutMass_pos he' one_pos) hνmass (ENNReal.ofReal_le_ofReal hD) hTrace
  have hZ : covWeight (signedConv ν ν) ≤ Z := cov_weight_conv_self ν hβ hAt hνs hclose hweak
  have hθ : covWeight (covForcing ε 1) ≤ C * E := by
    rw [covForcing]
    refine (covWeight_sub _ _).trans ?_
    rw [covWeight_smul]
    refine (add_le_add hTrace (mul_le_mul' hFactor hZ)).trans ?_
    calc _ = (V + D ^ 2 * V * Z) * E := by ring
      _ ≤ C * E := mul_le_mul' (by dsimp [C]; rw [add_assoc]; exact le_add_self) le_rfl
  have hCE : C * E = ENNReal.ofReal (C.toReal * ε ^ 2) := by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCt]
  refine ⟨hRbound'.trans ((mul_le_mul' (by dsimp [C]; exact le_self_add.trans le_self_add) le_rfl).trans_eq hCE), ?_⟩
  intro r hr0
  have hPfin1 : IsFiniteMeasure (fixedCutCov ε 1) := ⟨by rw [(hmass 1 one_pos).1]; exact ENNReal.ofReal_lt_top⟩
  have hV2fin1 : IsFiniteMeasure (fixedCutShape ε 2 1) := ⟨by rw [(hmass 1 one_pos).2]; exact ENNReal.ofReal_lt_top⟩
  have hPfin : IsFiniteMeasure (fixedCutCov ε r) := ⟨by rw [(hmass r hr0).1]; exact ENNReal.ofReal_lt_top⟩
  have hV2fin : IsFiniteMeasure (fixedCutShape ε 2 r) := ⟨by rw [(hmass r hr0).2]; exact ENNReal.ofReal_lt_top⟩
  have hseriesr := (H4 ε he hh4 r hr0).2.2.1
  have hνscale := shiftedCov_scale ε hr0 hχ
  have hRscale := vertexDefect_scale ε hr0 hχ hg0
  have hden := (H3 ε he hh3).1 1 one_pos |>.1
  have hscale := covForcing_scale hr0 hRscale hνscale (hQα r hr0) (hQα 1 one_pos) hden
  have hθ₂ : ∫⁻ x, squareWeight x ∂(covForcing ε r).variation ≤ ENNReal.ofReal (C.toReal * ε ^ 2 * r ^ (alphaExp ε + 2)) := by
    rw [hscale, signed_square_dilate _ hr0, ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal * ε ^ 2), ← hCE, mul_comm (C * E)]
    exact mul_le_mul' le_rfl ((weight_square_le _).trans hθ)
  have hθi : ∫⁻ x, inverseSquare x ∂(covForcing ε r).variation ≤ ENNReal.ofReal (C.toReal * ε ^ 2 * r ^ (alphaExp ε - 2)) := by
    rw [hscale, signed_inverse_dilate _ hr0, ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal * ε ^ 2), ← hCE, mul_comm (C * E)]
    exact mul_le_mul' le_rfl ((weight_inverse_le _).trans hθ)
  have hSy := H11 ε he hh11 r hr0
  have heven := covForcing_even (shiftedCov_even ε r hSy.1) (vertexDefect_even hSy.1 (hSy.2 2 (by norm_num)).1) (hQα r hr0)
  have hθzero := ((H3 ε he hh3).1 r hr0).2.1
  exact ⟨hθ₂, hθi, heven, fun q => signedFourier_square_bound _ hθzero (by positivity) hθ₂ q⟩

end Phi44Eps.Proofs
