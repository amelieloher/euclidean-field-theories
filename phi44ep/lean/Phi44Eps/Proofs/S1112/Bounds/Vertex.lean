module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.Bounds.StarForcing
import Phi44Eps.Proofs.S1112.Bounds.VertexFlow
import Phi44Eps.Proofs.S8.Mass.Kernels

/-!
# Vertex forcing of second order

Paper lines 4456–4471. Combine the exact vertex equation with the two close
points, the uniform moments, and the shifted covariance close-points estimate.
All constants in the final bound are selected before `ε`.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

open Bounds

private theorem vertex_shape_weight {m : ℕ} [NeZero m] (μ : Measure (Fin m → Space)) {a C₁ C₂ : ℝ} (ha : 0 ≤ a)
    (h₁ : ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂μ ≤ ENNReal.ofReal (C₁ * a))
    (h₂ : ∫⁻ z, inverseSquare (z 0 - z 1) ∂μ ≤ ENNReal.ofReal (C₂ * a)) :
    ∫⁻ z, vertexWeight z ∂μ ≤ (ENNReal.ofReal C₁ + ENNReal.ofReal C₂) * ENNReal.ofReal a := by
  rw [vertexWeight_integral, add_mul, ← ENNReal.ofReal_mul' ha, ← ENNReal.ofReal_mul' ha]
  exact add_le_add h₁ h₂

private theorem finite_cutShape {ε : ℝ} {n : ℕ} {r : ℝ} [IsFiniteMeasure (fixedShape ε n)] :
    IsFiniteMeasure (fixedCutShape ε n r) := by
  refine ⟨?_⟩
  rw [fixedCutShape, Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The vertex forcing equation and its second-order weighted bound. -/
public theorem vertexForcingBound_of (h1 : Phi44Eps.CloseTwoPoints.Stmt) (_h2 : Phi44Eps.SpreadLossOfMemory.Stmt) (_h3 : Phi44Eps.CutoffCovarianceFlow.Stmt) (h4 : Phi44Eps.ShiftedCovariance.partMass.Stmt) (h5 : Phi44Eps.ShiftedCovariance.partClose.Stmt) (_h6 : Phi44Eps.SpreadLawTransform.Stmt) (_h7 : Phi44Eps.FixedShapeLeading.Stmt) (h8 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) (h9 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h10 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h11 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (_h12 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt) : Phi44Eps.VertexForcingBound.Stmt := by
  obtain ⟨C1, ε1, hε1, H1⟩ := h1
  obtain ⟨_, ε4, hε4, H4⟩ := h4
  obtain ⟨C5, ε5, hε5, H5⟩ := h5
  obtain ⟨ε8, hε8, H8⟩ := h8
  obtain ⟨C9, ε9, hε9, H9⟩ := h9
  obtain ⟨C10, ε10, hε10, H10⟩ := h10
  obtain ⟨ε11, hε11, H11⟩ := h11
  obtain ⟨_, _, D, hD⟩ := InsertionMass.exists_cutMass_bounds (R₀ := 1) le_rfl
  let k := 2 * Real.pi ^ 2 / 9
  have hk : 0 < k := by dsimp [k]; positivity
  let G := ENNReal.ofReal (6 * (k + |C9|))
  let A := ENNReal.ofReal |C5|
  let M := ENNReal.ofReal C10 + ENNReal.ofReal C1 + A + 1
  let Q := 2 * |D| * (4 * Real.pi) ^ (-(3 / 2) : ℝ)
  let Q₀ := ENNReal.ofReal Q
  let N := M + Q₀ * M
  let J := 2 * A * N
  let W := 16 * N ^ 4 + J * N ^ 2
  let K := 3 * G * W + ENNReal.ofReal (1 / 2) * (Q₀ * M)
  have hGt : G ≠ ∞ := ENNReal.ofReal_ne_top
  have hAt : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hMt : M ≠ ∞ := by dsimp [M]; finiteness
  have hQt : Q₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hNt : N ≠ ∞ := by dsimp [N]; finiteness
  have hJt : J ≠ ∞ := by dsimp [J]; finiteness
  have hWt : W ≠ ∞ := by dsimp [W]; finiteness
  have hKt : K ≠ ∞ := by dsimp [K]; finiteness
  refine ⟨K.toReal, min (min ε1 ε4) (min (min ε5 ε8) (min (min ε9 ε10) (min ε11 (min (1 / 5) (k / (|C9| + 1)))))), by positivity, ?_⟩
  intro ε he hlt
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨e1, e4⟩, ⟨e5, e8⟩, ⟨e9, e10⟩, e11, eε, eg⟩ := hlt
  have he' : ε < 1 := by linarith
  obtain ⟨_, _, hg, _, hshape, hmass⟩ := H9 ε he e9
  change |fixedCoupling ε - k * ε| ≤ C9 * ε ^ 2 at hg
  have hg1 : 0 ≤ fixedCoupling ε := by
    have hs := (lt_div_iff₀ (by positivity : 0 < |C9| + 1)).mp eg
    have h := (abs_le.mp hg).1
    have hh := mul_le_mul_of_nonneg_right (le_abs_self C9) (sq_nonneg ε)
    nlinarith only [h, hh, mul_lt_mul_of_pos_right hs he, sq_nonneg ε]
  have hg2 : ENNReal.ofReal (6 * fixedCoupling ε) ≤ G * ENNReal.ofReal ε := by
    dsimp [G]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := (abs_le.mp hg).2
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hc := mul_le_mul_of_nonneg_right (le_abs_self C9) (sq_nonneg ε)
    have hd := mul_le_mul_of_nonneg_left hε2 (abs_nonneg C9)
    linarith only [hh, hc, hd]
  have hfinite (r : ℝ) (hr : 0 < r) : IsFiniteMeasure (fixedCutCov ε r) ∧ IsFiniteMeasure (fixedCutShape ε 2 r) ∧ IsFiniteMeasure (fixedCutShape ε 3 r) := by
    have h2 := hshape 2 (by norm_num)
    have h3 := hshape 3 (by norm_num)
    exact ⟨⟨by rw [(hmass r hr).1]; exact ENNReal.ofReal_lt_top⟩, finite_cutShape, finite_cutShape⟩
  have hsym (r : ℝ) (hr : 0 < r) : IsEvenMeasure (fixedCutCov ε r) ∧ IsEvenMeasure (fixedCutShape ε 2 r) :=
    ⟨(H11 ε he e11 r hr).1, ((H11 ε he e11 r hr).2 2 (by norm_num)).1⟩
  have hzero (r : ℝ) (hr : 0 < r) : vertexDefect ε r univ = 0 := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := H4 ε he e4 r hr
    exact h
  refine ⟨vertex_flow he he' hg1 hfinite hsym (fun r hr => (H8 ε he e8 r hr).1) (fun r hr => (H8 ε he e8 r hr).2.1) hzero, ?_⟩
  let E := ENNReal.ofReal ε
  let P := fixedCutCov ε 1
  let T := pairTrace ε 1 (fixedCutShape ε 2 1)
  let β := 2 - alphaExp ε
  have hβ : 0 < β := by dsimp [β, alphaExp]; linarith
  have hβ' : β ≤ 2 := by dsimp [β, alphaExp]; linarith
  obtain ⟨hPfin, hV2fin, hV3fin⟩ := hfinite 1 one_pos
  have hQ (x : Space) : cutDensity ε 1 x ≤ Q := by
    have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
    have hα' : alphaExp ε ≤ 2 := by unfold alphaExp; linarith
    have hd : 0 ≤ cutMass ε 1 := InsertionMass.cutMass_nonneg ⟨he.le, eε.le⟩ one_pos
    have hD' : cutMass ε 1 ≤ |D| := (hD ε ⟨he.le, eε.le⟩).2.trans (le_abs_self _)
    refine (cutDensity_upper (mul_nonneg hα hd) x).trans ?_
    simp only [cutDensity, spaceHeatKernel, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, neg_zero, Real.exp_zero,
      one_pow, mul_one, Q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hα' hD' hd (by norm_num)) (Real.rpow_nonneg (by positivity) _)
  have hTfin : IsFiniteMeasure T := by
    have hk' : Measurable (cutDensity ε 1) := by unfold cutDensity spaceHeatKernel; fun_prop
    have := finite_configTrace (m := 2) (cutDensity ε 1) hk' hQ (fixedCutShape ε 2 1)
    dsimp [T, pairTrace]
    infer_instance
  have hp0 : ∫⁻ x, spatialMoment x ∂P ≤ M := (H10 ε he e10).1.trans (by dsimp [M]; exact le_self_add.trans (le_self_add.trans le_self_add))
  have hv2 : ∫⁻ z, vertexWeight z ∂fixedCutShape ε 2 1 ≤ M * E := by
    have hh := vertex_shape_weight (fixedCutShape ε 2 1) he.le (by simpa only [Nat.reduceSub, pow_one] using (H10 ε he e10).2 2 (Or.inl rfl)) (H1 ε he e1).1
    exact hh.trans (mul_le_mul' (by dsimp [M]; exact le_self_add.trans le_self_add) le_rfl)
  have hv3 : ∫⁻ z, vertexWeight z ∂fixedCutShape ε 3 1 ≤ M * E ^ 2 := by
    have hh := vertex_shape_weight (fixedCutShape ε 3 1) (sq_nonneg ε) (by simpa only [Nat.reduceSub] using (H10 ε he e10).2 3 (Or.inr rfl)) (H1 ε he e1).2
    rw [ENNReal.ofReal_pow he.le] at hh
    exact hh.trans (mul_le_mul' (by dsimp [M]; exact le_self_add.trans le_self_add) le_rfl)
  have hTweight : ∫⁻ x, (spatialMoment x + inverseSquare x) ∂T ≤ Q₀ * M * E := by
    refine (pairTrace_weight_bound hQ _).trans ?_
    rw [mul_assoc]; exact mul_le_mul' le_rfl hv2
  have hMN : M ≤ N := le_self_add
  have hQMN : Q₀ * M ≤ N := le_add_self
  have hAM : A ≤ M := by dsimp [M]; exact le_add_self.trans le_self_add
  have hPN : ∫⁻ x, spatialMoment x ∂P ≤ N := hp0.trans hMN
  have hTN : ∫⁻ x, spatialMoment x ∂T ≤ N * E := (lintegral_mono fun x => le_self_add).trans (hTweight.trans (mul_le_mul' hQMN le_rfl))
  have hPclose (y : Space) (hy : y ≠ 0) : ∫⁻ x, inverseSquare (x - y) ∂P ≤ A * (1 + inversePower β y) := by
    refine ((H5 ε he e5).1 P (Or.inl rfl) y hy).1.trans ?_
    have hh : ENNReal.ofReal (C5 * (1 + ‖y‖ ^ (alphaExp ε - 2))) ≤ ENNReal.ofReal (|C5| * (1 + ‖y‖ ^ (alphaExp ε - 2))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine hh.trans_eq ?_
    rw [show alphaExp ε - 2 = -β by dsimp [β]; ring, close_bound_power (abs_nonneg C5) y hy]
  have hPβ : ∫⁻ x, inversePower β x ∂P ≤ A := by
    refine inversePower_at_origin P (fun y hy => ?_)
    simp only [inversePower, ENNReal.rpow_neg]
    exact ((H5 ε he e5).1 P (Or.inl rfl) y hy).2.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hPne : ∀ᵐ x ∂P, x ≠ 0 := ae_ne_zero_of_inversePower hβ P (ne_top_of_le_ne_top hAt hPβ)
  have hTβ : ∫⁻ x, inversePower β x ∂T ≤ N * E := (inversePower_bound_of_square hβ.le hβ' T).trans (hTweight.trans (mul_le_mul' hQMN le_rfl))
  have hTne : ∀ᵐ x ∂T, x ≠ 0 := ae_ne_zero_of_inversePower hβ T (ne_top_of_le_ne_top (by finiteness) hTβ)
  have hPP : ∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod P ≤ J := by
    refine (pair_inverse_bound P P hPne hPclose).trans ?_
    calc A * (P univ + ∫⁻ y, inversePower β y ∂P) ≤ A * (N + N) :=
          mul_le_mul' le_rfl (add_le_add ((mass_le_spatialMoment P).trans hPN) (hPβ.trans (hAM.trans hMN)))
      _ = J := by dsimp [J]; ring
  have hPT : ∫⁻ p, inverseSquare (p.1 - p.2) ∂P.prod T ≤ J * E := by
    refine (pair_inverse_bound P T hTne hPclose).trans ?_
    calc A * (T univ + ∫⁻ y, inversePower β y ∂T) ≤ A * (N * E + N * E) :=
          mul_le_mul' le_rfl (add_le_add ((mass_le_spatialMoment T).trans hTN) hTβ)
      _ = J * E := by dsimp [J]; ring
  have hStar := star_weights P T N J E hPN hTN hPP hPT
  have hV3trace : ∫⁻ z, vertexWeight z ∂configTrace (cutDensity ε 1) (m := 4) (fixedCutShape ε 3 1) ≤ Q₀ * M * E ^ 2 := by
    have hk' : Measurable (cutDensity ε 1) := by unfold cutDensity spaceHeatKernel; fun_prop
    refine (trace_vertex_weight_bound hk' hQ _).trans ?_
    rw [mul_assoc]; exact mul_le_mul' le_rfl hv3
  have hbound := forcing_weight_bound ε he.le hGt hWt (ENNReal.mul_ne_top hQt hMt) hg2 hStar.1 hStar.2 hV3trace
  change (∫⁻ z, vertexWeight z ∂(vertexForcing ε 1).variation) ≤ ENNReal.ofReal (K.toReal * ε ^ 2)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKt, ENNReal.ofReal_pow he.le]
  exact hbound

end Phi44Eps.Proofs
