module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.Bounds.Scalar
import Phi44Eps.Proofs.S1112.Bounds.NormalizedShift
import Phi44Eps.Proofs.S1112.Bounds.NormalizedFree
import Phi44Eps.Proofs.S1112.Free.Fourier
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S10.Calculus.Signed

/-!
# The covariance defect formula

Paper lines 4501–4506. Variation of constants for the normalized transforms.
To justify the initial limit and absolute convergence without the uniform
forcing estimate, use the finite second moment and the free symbol formula.
The constants for these preliminary estimates may depend on fixed `ε` and `q`.
-/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs

namespace Bounds

private theorem abs_signed_cos_le (μ : SignedMeasure Space) (q : Space) :
    |signedFourier μ q| ≤ μ.variation.real univ := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have h : ‖signedFourier μ q‖ₑ ≤ μ.variation univ := by
    refine (KernelNorm.enorm_integral_le μ (fun x => Real.cos ⟪q, x⟫)).trans ?_
    calc (∫⁻ x, ‖Real.cos ⟪q, x⟫‖ₑ ∂μ.variation) ≤ ∫⁻ _ : Space, 1 ∂μ.variation :=
          lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (Real.abs_cos_le_one _)
      _ = _ := by simp
  rw [← ofReal_norm, ← ofReal_measureReal] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private theorem moment_integrable {μ : Measure Space} {M : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ 2) ∂μ ≤ ENNReal.ofReal M) :
    Integrable (fun x => ‖x‖ ^ 2) μ := by
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun x => sq_nonneg _)).mp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by linarith)).trans h)

/-- The nonuniform bounds needed at the singular endpoint of the scalar equation. -/
private theorem defect_initial {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    {q : Space} {b : ℝ} (hb : 0 ≤ b)
    (hflow : ∀ t > 0, HasDerivAt (fun t => signedFourier (covDefect ε t) q)
      (t⁻¹ * (cutDensityFourier ε t q * (signedFourier (shiftedCov ε t) q + freeCutFourier ε t q) * signedFourier (covDefect ε t) q -
      1 / 2 * signedFourier (covForcing ε t) q)) t)
    (hcoef : ∀ t > 0, |cutDensityFourier ε t q * (signedFourier (shiftedCov ε t) q + freeCutFourier ε t q)| ≤ b)
    (hy : 1 ≤ fixedMass ε) (hy' : fixedMass ε ≤ 3 / 2)
    (hmass : ∀ t > 0, fixedCutCov ε t univ = ENNReal.ofReal (fixedMass ε / cutMass ε t))
    (hmoment : Integrable (fun x : Space => ‖x‖ ^ 2) (fixedCutCov ε 1))
    (hshift : ∀ t > 0, ∀ q : Space, 0 < 1 - massShift ε t * measureFourier (fixedCutCov ε t) q ∧
      signedFourier (shiftedCov ε t) q = measureFourier (fixedCutCov ε t) q / (1 - massShift ε t * measureFourier (fixedCutCov ε t) q)) :
    ContinuousOn (fun t => cutDensityFourier ε t q * (signedFourier (shiftedCov ε t) q + freeCutFourier ε t q)) (Ioi 0) ∧
    ContinuousOn (fun t => signedFourier (covForcing ε t) q) (Ioi 0) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t > 0,
      |signedFourier (covDefect ε t) q| ≤ K * t ^ (alphaExp ε + 2) ∧
      |signedFourier (covForcing ε t) q| ≤ K * t ^ (alphaExp ε + 2) := by
  obtain ⟨KB, hKB, B', hBc, hB⟩ := shiftedNormalized he' hy hy' hmass hmoment hshift q
  obtain ⟨KG, hKG, G', hGc, hG⟩ := freeNormalized he.le he' q
  let B : ℝ → ℝ := fun t => cutMass ε t * signedFourier (shiftedCov ε t) q
  let G : ℝ → ℝ := fun t => cutMass ε t * freeCutFourier ε t q
  let H : ℝ → ℝ := fun t => B t - G t
  let H' : ℝ → ℝ := fun t => B' t - G' t
  let Γ := Real.Gamma (1 - alphaExp ε / 2)
  let α := alphaExp ε
  let p := α + 2
  let F : ℝ → ℝ := fun t => signedFourier (covDefect ε t) q
  let T : ℝ → ℝ := fun t => signedFourier (covForcing ε t) q
  let A : ℝ → ℝ := fun t => cutDensityFourier ε t q * (signedFourier (shiftedCov ε t) q + freeCutFourier ε t q)
  have hα : 0 ≤ α := by dsimp [α, alphaExp]; linarith
  have hΓ : 0 < Γ := FreeField.gamma_pos he'
  have hH (t : ℝ) (ht : 0 < t) : |H t| ≤ (KB + KG) * t ^ 2 := by
    have hbnd := abs_sub (B t - 1) (G t - 1)
    have heq : H t = (B t - 1) - (G t - 1) := by dsimp [H]; ring
    rw [heq]
    exact hbnd.trans ((add_le_add (hB t ht).2.1 (hG t ht).2.1).trans_eq (by ring))
  have hH' (t : ℝ) (ht : 0 < t) : |H' t| ≤ (KB + KG) * t :=
    (abs_sub _ _).trans ((add_le_add (hB t ht).2.2 (hG t ht).2.2).trans_eq (by ring))
  have hHder (t : ℝ) (ht : 0 < t) : HasDerivAt H (H' t) t := ((hB t ht).1).sub (hG t ht).1
  have hHc : ContinuousOn H (Ioi 0) := fun t ht => (hHder t ht).continuousAt.continuousWithinAt
  have hAeq (t : ℝ) : A t = α * Real.exp (-(t ^ 2 * ‖q‖ ^ 2)) * (B t + G t) := by dsimp [A, α, B, G, cutDensityFourier]; ring
  have hBc' : ContinuousOn B (Ioi 0) := fun t ht => (hB t ht).1.continuousAt.continuousWithinAt
  have hGc' : ContinuousOn G (Ioi 0) := fun t ht => (hG t ht).1.continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Ioi 0) := by
    rw [show A = fun t => α * Real.exp (-(t ^ 2 * ‖q‖ ^ 2)) * (B t + G t) from funext hAeq]
    exact (continuous_const.mul (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t ^ 2 * ‖q‖ ^ 2)))).continuousOn.mul (hBc'.add hGc')
  have hFeq (t : ℝ) (ht : 0 < t) : F t = Γ * t ^ α * H t := by
    obtain ⟨_, _, _, hmassfree, hfree⟩ := freeCutoffFieldFourier ε he.le he' t ht
    have : IsFiniteMeasure (freeCutCov ε t) := ⟨by rw [hmassfree]; exact ENNReal.ofReal_lt_top⟩
    have hd := FreeField.cutMass_pos he' ht
    rw [show F t = signedFourier (covDefect ε t) q from rfl, defect_fourier_eq q, hfree q]
    have hscale : Γ * t ^ α = (cutMass ε t)⁻¹ := (FreeField.inv_cutMass ht).symm
    rw [hscale]
    dsimp [H, B, G]
    rw [← mul_sub, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  let D : ℝ → ℝ := fun t => t⁻¹ * (Γ * t ^ α * (α * H t + t * H' t))
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt F (D t) t := by
    have hh := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).const_mul Γ).mul (hHder t ht)
    have hh' : HasDerivAt (fun t => Γ * t ^ α * H t) (D t) t := by
      refine hh.congr_deriv ?_
      dsimp [D]
      rw [Real.rpow_sub_one ht.ne']
      field_simp
    apply hh'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs using hFeq s hs
  have hTeq (t : ℝ) (ht : 0 < t) : T t = 2 * (A t * F t - t * D t) := by
    have hh := (hflow t ht).unique (hD t ht)
    change t⁻¹ * (A t * F t - 1 / 2 * T t) = D t at hh
    have hh' : A t * F t - 1 / 2 * T t = t * D t := by
      rw [← hh, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    linarith only [hh']
  have hDc : ContinuousOn D (Ioi 0) := by
    have hrp : ContinuousOn (fun t : ℝ => t ^ α) (Ioi 0) := fun t ht => (Real.continuousAt_rpow_const t α (Or.inl ht.ne')).continuousWithinAt
    have hHc' : ContinuousOn H' (Ioi 0) := hBc.sub hGc
    exact (continuousOn_id.inv₀ (fun _ hx => hx.ne')).mul ((continuousOn_const.mul hrp).mul ((continuousOn_const.mul hHc).add (continuousOn_id.mul hHc')))
  have hFc : ContinuousOn F (Ioi 0) := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hTc : ContinuousOn T (Ioi 0) := (continuousOn_const.mul ((hAc.mul hFc).sub (continuousOn_id.mul hDc))).congr (fun t ht => hTeq t ht)
  let L := Γ * (KB + KG)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hF (t : ℝ) (ht : 0 < t) : |F t| ≤ L * t ^ p := by
    rw [hFeq t ht, abs_mul, abs_of_nonneg (show 0 ≤ Γ * t ^ α by positivity)]
    calc Γ * t ^ α * |H t| ≤ Γ * t ^ α * ((KB + KG) * t ^ 2) := mul_le_mul_of_nonneg_left (hH t ht) (by positivity)
      _ = _ := by dsimp [L, p]; rw [Real.rpow_add ht, Real.rpow_two]; ring
  have hboundD (t : ℝ) (ht : 0 < t) : |t * D t| ≤ (α + 1) * L * t ^ p := by
    dsimp [D]
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, abs_mul, abs_of_nonneg (show 0 ≤ Γ * t ^ α by positivity)]
    have hh : |α * H t + t * H' t| ≤ (α + 1) * (KB + KG) * t ^ 2 := by
      calc |α * H t + t * H' t| ≤ |α * H t| + |t * H' t| := abs_add_le _ _
        _ ≤ α * ((KB + KG) * t ^ 2) + t * ((KB + KG) * t) := by
          rw [abs_mul, abs_of_nonneg hα, abs_mul, abs_of_pos ht]
          exact add_le_add (mul_le_mul_of_nonneg_left (hH t ht) hα) (mul_le_mul_of_nonneg_left (hH' t ht) ht.le)
        _ = _ := by ring
    calc Γ * t ^ α * |α * H t + t * H' t| ≤ Γ * t ^ α * ((α + 1) * (KB + KG) * t ^ 2) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by dsimp [L, p]; rw [Real.rpow_add ht, Real.rpow_two]; ring
  let K := L + 2 * (b * L + (α + 1) * L)
  refine ⟨hAc, hTc, K, by dsimp [K]; positivity, fun t ht => ⟨(hF t ht).trans ?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg ht.le _)
  · change |T t| ≤ K * t ^ p
    rw [hTeq t ht, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |A t * F t - t * D t| ≤ 2 * (|A t| * |F t| + |t * D t|) := by rw [← abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      _ ≤ 2 * (b * (L * t ^ p) + (α + 1) * L * t ^ p) := by
        gcongr; exact hcoef t ht; exact hF t ht; exact hboundD t ht
      _ = 2 * (b * L + (α + 1) * L) * t ^ p := by ring
      _ ≤ K * t ^ p := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) (Real.rpow_nonneg ht.le _)

end Bounds

open Bounds

/-- The formula of line 4504, with the growth bound of line 4506. -/
public theorem covarianceDefectFormula_of (_h1 : Phi44Eps.CloseTwoPoints.Stmt) (_h2 : Phi44Eps.SpreadLossOfMemory.Stmt) (h3 : Phi44Eps.CutoffCovarianceFlow.Stmt) (h4 : Phi44Eps.ShiftedCovariance.partMass.Stmt) (_h5 : Phi44Eps.ShiftedCovariance.partClose.Stmt) (_h6 : Phi44Eps.SpreadLawTransform.Stmt) (_h7 : Phi44Eps.FixedShapeLeading.Stmt) (_h8 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) (h9 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h10 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (_h11 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (_h12 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt) : Phi44Eps.CovarianceDefectFormula.Stmt := by
  obtain ⟨ε3, hε3, H3⟩ := h3
  obtain ⟨C4, ε4, hε4, H4⟩ := h4
  obtain ⟨C9, ε9, hε9, H9⟩ := h9
  obtain ⟨C10, ε10, hε10, H10⟩ := h10
  let C := 2 * |C4|
  refine ⟨C, min (min ε3 ε4) (min (min ε9 ε10) (min (1 / 5) (min (1 / (8 * (C + 1))) (1 / (2 * (|C9| + 1)))))), by positivity, ?_⟩
  intro ε he hlt r hr q
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨e3, e4⟩, ⟨e9, e10⟩, e1, eC, e9C⟩ := hlt
  have he1 : ε < 1 := by linarith
  obtain ⟨hy, hy', _, _, _, hm⟩ := H9 ε he e9
  have hy'' : fixedMass ε ≤ 3 / 2 := by
    have hsmall := (lt_div_iff₀ (by positivity : 0 < 2 * (|C9| + 1))).mp e9C
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C9) he.le]
  have hsmall : C * ε < 1 / 8 := by
    have := (lt_div_iff₀ (by positivity : 0 < 8 * (C + 1))).mp eC
    linarith only [this, he]
  let α := alphaExp ε
  let b := 2 * α + C * ε
  have hα : 0 < α := by dsimp [α, alphaExp]; linarith
  have hα' : α ≤ 8 / 5 := by dsimp [α, alphaExp]; linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbp : b < α + 2 := by dsimp [b]; linarith
  have hcoef (t : ℝ) (ht : 0 < t) : |cutDensityFourier ε t q * (signedFourier (shiftedCov ε t) q + freeCutFourier ε t q)| ≤ b := by
    obtain ⟨_, _, _, hv, _, _, _, _⟩ := H4 ε he e4 t ht
    have hd := FreeField.cutMass_pos he1 ht
    have h4b : |signedFourier (shiftedCov ε t) q| ≤ (1 + |C4| * ε) / cutMass ε t := by
      refine (abs_signed_cos_le _ _).trans ?_
      have hx := ENNReal.toReal_le_of_le_ofReal (show 0 ≤ (1 + |C4| * ε) / cutMass ε t by positivity)
        (hv.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C4) he.le]) hd.le)))
      exact hx
    have hfree := FreeField.freeCutFourier_le he.le he1 ht q
    have hfreepos := FreeField.freeCutFourier_pos he.le he1 ht q
    have hQ : 0 ≤ cutDensityFourier ε t q := by unfold cutDensityFourier; positivity
    have hQ' : cutDensityFourier ε t q ≤ α * cutMass ε t := by
      exact mul_le_of_le_one_right (mul_nonneg hα.le hd.le) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    rw [abs_mul, abs_of_nonneg hQ]
    calc
      cutDensityFourier ε t q * |signedFourier (shiftedCov ε t) q + freeCutFourier ε t q| ≤ α * cutMass ε t * ((1 + |C4| * ε) / cutMass ε t + (cutMass ε t)⁻¹) := by
        refine mul_le_mul hQ' ?_ (abs_nonneg _) (by positivity)
        exact (abs_add_le _ _).trans (add_le_add h4b (by simpa only [abs_of_pos hfreepos] using hfree))
      _ = α * (2 + |C4| * ε) := by field_simp; ring
      _ ≤ b := by
        dsimp [b, C]
        nlinarith [mul_le_mul_of_nonneg_right (show α ≤ 2 by linarith) (mul_nonneg (abs_nonneg C4) he.le)]
  have hflow (t : ℝ) (ht : 0 < t) := ((H3 ε he e3).1 t ht).2.2.1 q
  have hshift (t : ℝ) (ht : 0 < t) := (H4 ε he e4 t ht).2.2.2.2.2.1
  obtain ⟨hAc, hTc, K, hK, hF⟩ := Bounds.defect_initial he he1 hb hflow hcoef hy hy'' (fun t ht => (hm t ht).1)
    (moment_integrable (H10 ε he e10).1) hshift
  exact scalarFormula hr hbp hK hAc hTc hflow (fun t ht => (le_abs_self _).trans (hcoef t ht)) (fun t ht => hF t ht.1)

end Phi44Eps.Proofs
