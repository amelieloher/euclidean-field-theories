module

public import KPZ.Proofs.Sec07.Covariance.Series
import KPZ.Proofs.Sec07.Covariance.LowModes
import KPZ.Proofs.Sec07.Covariance.Spectrum

/-! The cutoff and quadrature errors in the uniform covariance bounds. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Covariance

private theorem cutoff_bound (η : Mollifier) (ψ : MatrixBump) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, ∀ s ≥ 0, ∀ k,
      ‖spectralWeight η ψ d k * (-heatRate k) ^ j * Real.exp (-heatRate k * s) -
        planarJet ψ j s k‖ ≤ (A * d ^ 2) * planeEnvelope k := by
  obtain ⟨A, hA, hf⟩ := jetWeight_bound ψ j
  refine ⟨A, hA, fun d s hs k => ?_⟩
  let c := cosineTransform η (d • k)
  have hc := cosineTransform_cutoff η d k
  change 0 ≤ 1 - c ^ 6 ∧ 1 - c ^ 6 ≤ _ at hc
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (heatRate_nonneg k)) hs)
  have hnorm : ‖c ^ 6 - 1‖ = 1 - c ^ 6 := by
    exact abs_of_nonpos (by linarith only [hc.1]) |>.trans (by ring)
  rw [spectralWeight, planarJet,
    show planarWeight ψ k * c ^ 6 * (-heatRate k) ^ j * Real.exp (-heatRate k * s) -
      planarWeight ψ k * (-heatRate k) ^ j * Real.exp (-heatRate k * s) =
      (planarWeight ψ k * (-heatRate k) ^ j) * (c ^ 6 - 1) * Real.exp (-heatRate k * s) by ring,
    norm_mul, norm_mul, hnorm, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hw : ‖planarWeight ψ k * (-heatRate k) ^ j‖ * (1 - c ^ 6) ≤
      (A * ((1 + ‖k‖) ^ 5)⁻¹) * (d ^ 2 * ‖k‖ ^ 2) :=
    mul_le_mul (hf k) hc.2 hc.1 (by positivity)
  have hb : ‖k‖ ^ 2 * ((1 + ‖k‖) ^ 5)⁻¹ ≤ planeEnvelope k := by
    rw [planeEnvelope, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, show (5 : ℕ) = 2 + 3 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg k) (by linarith) 2) (by positivity)
  calc
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hc.1) he
    _ ≤ _ := hw
    _ = (A * d ^ 2) * (‖k‖ ^ 2 * ((1 + ‖k‖) ^ 5)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

private theorem quadrature_normalization {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    (l.toReal ^ 2)⁻¹ = ((2 * Real.pi) ^ 2)⁻¹ * (2 * Real.pi / l.toReal) ^ 2 := by
  have hL := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  field_simp [Real.pi_ne_zero, hL.ne']

private theorem one_order (η : Mollifier) (ψ : MatrixBump) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ s ∈ Icc (0 : ℝ) 2,
      |covarianceJet η ψ d l j s| ≤ C ∧
      |covarianceJet η ψ d l j s - ((2 * Real.pi) ^ 2)⁻¹ * ∫ k, planarJet ψ j s k| ≤
        C * (d ^ 2 + l.toReal⁻¹) := by
  obtain ⟨A, B, hA, hB, h⟩ := planarJet_estimates ψ j
  obtain ⟨D, hD, hcut⟩ := cutoff_bound η ψ j
  let E := ∫ x, planeEnvelope x
  have hE : 0 ≤ E := integral_nonneg planeEnvelope_nonneg
  let K := ((2 * Real.pi) ^ 2)⁻¹
  have hK : 0 ≤ K := by positivity
  let U := K * (A * (17 ^ 3 * E))
  let V := K * (D * (17 ^ 3 * E))
  let W := K * (B * (2 * Real.pi) * E)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨U + V + W, by positivity, fun d l hl hlt s hs => ?_⟩
  let δ := 2 * Real.pi / l.toReal
  let k := angularFrequency l
  let f := planarJet ψ j s
  let g (m : Fin 2 → ℤ) := spectralWeight η ψ d (k m) * (-heatRate (k m)) ^ j *
    Real.exp (-heatRate (k m) * s)
  let H := fun m => planeEnvelope (k m)
  have hδ := angularStep_pos hl hlt
  have h₈ := angularStep_le_eight hl hlt
  have hL := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  have hks : k = grid δ := funext (KPZ.Covariance.angular_eq_grid l)
  have henv := grid_envelope hδ h₈
  have hHs : Summable H := by simpa only [H, hks] using henv.1
  have hH : δ ^ 2 * (∑' m, H m) ≤ 17 ^ 3 * E := by
    simpa only [E, H, hks] using henv.2
  have hfg (m : Fin 2 → ℤ) : ‖f (k m)‖ ≤ A * H m := (h s hs).1 _
  have hgs (m : Fin 2 → ℤ) : ‖g m‖ ≤ A * H m := by
    have hc : ‖cosineTransform η (d • k m) ^ 6‖ ≤ 1 := by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_cosineTransform_le_one η _)
    change ‖spectralWeight η ψ d (k m) * (-heatRate (k m)) ^ j *
      Real.exp (-heatRate (k m) * s)‖ ≤ _
    rw [spectralWeight, show planarWeight ψ (k m) * cosineTransform η (d • k m) ^ 6 *
      (-heatRate (k m)) ^ j * Real.exp (-heatRate (k m) * s) =
      f (k m) * cosineTransform η (d • k m) ^ 6 by unfold f planarJet; ring, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans (hfg m)
  have hfSum : Summable (fun m => f (k m)) := .of_norm_bounded (hHs.mul_left A) hfg
  have hgSum : Summable g := .of_norm_bounded (hHs.mul_left A) hgs
  have hsabs : ‖∑' m, g m‖ ≤ A * ∑' m, H m := by
    have hgNorm := Summable.of_nonneg_of_le (fun m => norm_nonneg (g m)) hgs (hHs.mul_left A)
    rw [← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hgNorm).trans (hgNorm.tsum_le_tsum hgs (hHs.mul_left A))
  have hdiff : ‖(∑' m, g m) - ∑' m, f (k m)‖ ≤ (D * d ^ 2) * ∑' m, H m := by
    have hgd (m : Fin 2 → ℤ) : ‖g m - f (k m)‖ ≤ (D * d ^ 2) * H m := hcut d s hs.1 _
    have hdn := Summable.of_nonneg_of_le (fun m => norm_nonneg (g m - f (k m)))
      hgd (hHs.mul_left (D * d ^ 2))
    rw [← hgSum.tsum_sub hfSum, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hdn).trans (hdn.tsum_le_tsum hgd (hHs.mul_left _))
  have hdisc : ‖δ ^ 2 * (∑' m, f (k m)) - ∫ x, f x‖ ≤ B * δ * E := by
    simp only [hks]
    exact grid_quadrature hδ h₈ (planarJet_integrable ψ j hs.1) (h s hs).1 ((h s hs).2 δ hδ h₈)
  have hc : covarianceJet η ψ d l j s = K * (δ ^ 2 * ∑' m, g m) := by
    rw [covarianceJet, quadrature_normalization hl hlt, mul_assoc]
  rw [hc]
  constructor
  · rw [← Real.norm_eq_abs, norm_mul, norm_mul, Real.norm_of_nonneg hK,
      Real.norm_of_nonneg (sq_nonneg δ)]
    calc
      _ ≤ K * (δ ^ 2 * (A * ∑' m, H m)) := by gcongr
      _ = K * (A * (δ ^ 2 * ∑' m, H m)) := by ring
      _ ≤ U := by
        dsimp only [U]
        gcongr
      _ ≤ _ := by linarith
  · rw [← Real.norm_eq_abs]
    change ‖K * (δ ^ 2 * ∑' m, g m) - K * (∫ x, f x)‖ ≤ _
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hK]
    have hsplit : δ ^ 2 * (∑' m, g m) - (∫ x, f x) =
        δ ^ 2 * ((∑' m, g m) - ∑' m, f (k m)) +
          (δ ^ 2 * (∑' m, f (k m)) - ∫ x, f x) := by ring
    have hcut' : ‖δ ^ 2 * ((∑' m, g m) - ∑' m, f (k m))‖ ≤
        (D * d ^ 2) * (17 ^ 3 * E) := by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg δ)]
      calc
        _ ≤ δ ^ 2 * ((D * d ^ 2) * ∑' m, H m) :=
          mul_le_mul_of_nonneg_left hdiff (sq_nonneg δ)
        _ = (D * d ^ 2) * (δ ^ 2 * ∑' m, H m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hH (by positivity)
    rw [hsplit]
    calc
      _ ≤ K * ((D * d ^ 2) * (17 ^ 3 * E) + B * δ * E) := mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hcut' hdisc)) hK
      _ = V * d ^ 2 + W * l.toReal⁻¹ := by dsimp only [V, W, δ]; rw [div_eq_mul_inv]; ring
      _ ≤ (U + V + W) * (d ^ 2 + l.toReal⁻¹) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d))
          (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hL.le))

public theorem covariance_estimates (η : Mollifier) (ψ : MatrixBump) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ s ∈ Icc (0 : ℝ) 2,
      ∀ j ≤ 3, |iteratedDerivWithin j (directionalCovariance η ψ d l) (Ici 0) s| ≤ C ∧
        |iteratedDerivWithin j (directionalCovariance η ψ d l) (Ici 0) s -
          iteratedDerivWithin j (directionalCovariance η ψ 0 ⊤) (Ici 0) s| ≤
          C * (d ^ 2 + l.toReal⁻¹) := by
  classical
  choose C hC h using one_order η ψ
  let T := ∑ j ∈ Finset.range 4, C j
  refine ⟨T, Finset.sum_nonneg (fun _ _ => hC _), fun d l hl hlt s hs j hj => ?_⟩
  rw [covariance_iteratedDeriv η ψ d hl hlt j hs.1, planeCovariance_iteratedDeriv η ψ j hs.1]
  have hle : C j ≤ T :=
    Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.mpr (by omega))
  obtain ⟨h₁, h₂⟩ := h j d l hl hlt s hs
  exact ⟨h₁.trans hle, h₂.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

end KPZ.Covariance
