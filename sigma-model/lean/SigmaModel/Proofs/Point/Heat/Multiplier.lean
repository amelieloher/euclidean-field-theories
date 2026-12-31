module

public import SigmaModel.Proofs.Bg.Oper.Heat.FormCalculus

/-! Bounded multiplier comparisons used in PointHeat and PointHeatGradient, L7717. -/

public section

open scoped NNReal InnerProductSpace

namespace SigmaModel.PointHeatProof

open Bg.Spectrum Bg.HeatCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

/-- A squared real multiplier yields the squared norm of its action. -/
theorem square_pairing (hP : IsCalculus P) {m : ℝ≥0 → ℝ}
    (hm : IsSymbol (fun r => (m r : ℂ))) (f : E) :
    (⟪f, P (fun r => ((m r ^ 2 : ℝ) : ℂ)) f⟫_ℂ).re =
      ‖P (fun r => (m r : ℂ)) f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    realSymbolAdjoint hP hm, ← mul_apply_eq_comp, ← hP.mul _ _ hm hm]
  simp [pow_two]

/-- Pairing comparison against a squared real filter. -/
theorem pairing_le_square (hP : IsCalculus P) {m k : ℝ≥0 → ℝ}
    (hm : IsSymbol (fun r => (m r : ℂ))) (hk : IsSymbol (fun r => (k r : ℂ)))
    (hle : ∀ r, m r ≤ k r ^ 2) (f : E) :
    (⟪f, P (fun r => (m r : ℂ)) f⟫_ℂ).re ≤ ‖P (fun r => (k r : ℂ)) f‖ ^ 2 := by
  rw [← square_pairing hP hk]
  apply calculusRealOrder hP hm _ hle
  simpa [pow_two] using symbolMul hk hk

/-- A bounded real symbol gives equal real pairings after interchanging the arguments. -/
theorem real_pairing_symm (hP : IsCalculus P) {m : ℝ≥0 → ℝ}
    (hm : IsSymbol (fun r => (m r : ℂ))) (f g : E) :
    (⟪f, P (fun r => (m r : ℂ)) g⟫_ℂ).re =
      (⟪g, P (fun r => (m r : ℂ)) f⟫_ℂ).re := by
  rw [← ContinuousLinearMap.adjoint_inner_left, realSymbolAdjoint hP hm]
  exact inner_re_symm (𝕜 := ℂ) _ _

/-- A nonnegative bounded real multiplier has nonnegative quadratic form. -/
theorem pairing_nonneg (hP : IsCalculus P) {m : ℝ≥0 → ℝ}
    (hm : IsSymbol (fun r => (m r : ℂ))) (hn : ∀ r, 0 ≤ m r) (f : E) :
    0 ≤ (⟪f, P (fun r => (m r : ℂ)) f⟫_ℂ).re :=
  (hP.positive _ hm (fun r => by simpa using hn r)).re_inner_nonneg_right f

/-- The low-energy comparison filter of L7708. -/
@[expose] noncomputable def lowFilter (t : ℝ) (r : ℝ≥0) : ℝ := (1 + t * (r : ℝ)).sqrt⁻¹

/-- The high-energy comparison filter of L7709. -/
@[expose] noncomputable def highFilter (t : ℝ) (r : ℝ≥0) : ℝ := (min 1 (t * (r : ℝ))).sqrt

@[expose] noncomputable def heatMultiplier (t : ℝ) (r : ℝ≥0) : ℝ := Real.exp (-t * (r : ℝ))

@[expose] noncomputable def energyMultiplier (t : ℝ) (r : ℝ≥0) : ℝ :=
  t * (r : ℝ) * Real.exp (-2 * t * (r : ℝ))

theorem lowFilter_sq {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0) :
    lowFilter t r ^ 2 = (1 + t * (r : ℝ))⁻¹ := by
  unfold lowFilter
  rw [inv_pow, Real.sq_sqrt (by positivity)]

theorem highFilter_sq {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0) :
    highFilter t r ^ 2 = min 1 (t * (r : ℝ)) := by
  exact Real.sq_sqrt (le_min zero_le_one (mul_nonneg ht r.2))

theorem lowFilter_symbol {t : ℝ} (ht : 0 ≤ t) :
    IsSymbol (fun r => (lowFilter t r : ℂ)) := by
  apply realSymbol (by unfold lowFilter; fun_prop) 1
  intro r
  have h : 1 ≤ 1 + t * (r : ℝ) := by have hu : 0 ≤ t * (r : ℝ) := mul_nonneg ht r.2; linarith [hu]
  rw [abs_of_nonneg (by unfold lowFilter; positivity)]
  apply inv_le_one_of_one_le₀
  exact (Real.sqrt_le_sqrt h).trans_eq' Real.sqrt_one

theorem highFilter_symbol (t : ℝ) :
    IsSymbol (fun r => (highFilter t r : ℂ)) := by
  apply realSymbol (by unfold highFilter; fun_prop) 1
  intro r
  rw [abs_of_nonneg (show 0 ≤ highFilter t r from Real.sqrt_nonneg _)]
  simp [highFilter]

theorem heatMultiplier_nonneg (t : ℝ) (r : ℝ≥0) : 0 ≤ heatMultiplier t r :=
  (Real.exp_pos _).le

theorem heatMultiplier_le_low {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0) :
    heatMultiplier t r ≤ lowFilter t r ^ 2 := by
  rw [lowFilter_sq ht, heatMultiplier, show -t * (r : ℝ) = -(t * (r : ℝ)) by ring,
    Real.exp_neg]
  exact inv_anti₀ (by positivity) (Real.add_one_le_exp _ |>.trans_eq' (by ring))

theorem heatMultiplier_defect {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0) :
    0 ≤ 1 - heatMultiplier t r ∧ 1 - heatMultiplier t r ≤ highFilter t r ^ 2 := by
  have h : -t * (r : ℝ) ≤ 0 := by have hu : 0 ≤ t * (r : ℝ) := mul_nonneg ht r.2; linarith [hu]
  unfold heatMultiplier
  rw [highFilter_sq ht]
  have he := Real.add_one_le_exp (-t * (r : ℝ))
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr h), le_min ?_ ?_⟩
  · linarith [Real.exp_pos (-t * (r : ℝ))]
  · linarith

theorem heatMultiplier_symbol {t : ℝ} (ht : 0 ≤ t) :
    IsSymbol (fun r => (heatMultiplier t r : ℂ)) := by
  apply realSymbol (by unfold heatMultiplier; fun_prop) 1
  intro r
  rw [abs_of_nonneg (heatMultiplier_nonneg t r), heatMultiplier]
  exact Real.exp_le_one_iff.mpr (by have hu : 0 ≤ t * (r : ℝ) := mul_nonneg ht r.2; linarith [hu])

theorem energyMultiplier_nonneg {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0) :
    0 ≤ energyMultiplier t r := by unfold energyMultiplier; positivity

theorem energyMultiplier_le_low {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0) :
    energyMultiplier t r ≤ lowFilter t r ^ 2 := by
  rw [lowFilter_sq ht, energyMultiplier]
  let u := t * (r : ℝ)
  have hu : 0 ≤ u := mul_nonneg ht r.2
  change u * Real.exp (-2 * t * (r : ℝ)) ≤ (1 + u)⁻¹
  rw [show -2 * t * (r : ℝ) = -(2 * u) by dsimp [u]; ring, Real.exp_neg]
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have he : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h := mul_le_mul he he (by positivity : 0 ≤ 1 + u) (Real.exp_pos u).le
  rw [← Real.exp_add, ← two_mul] at h
  calc
    u ≤ (1 + u) := by linarith
    _ = (1 + u)⁻¹ * ((1 + u) * (1 + u)) := by field_simp
    _ ≤ (1 + u)⁻¹ * Real.exp (2 * u) := mul_le_mul_of_nonneg_left h (by positivity)

theorem energyMultiplier_le_high {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0) :
    energyMultiplier t r ≤ highFilter t r ^ 2 := by
  rw [highFilter_sq ht]
  apply le_min
  · exact (energyMultiplier_le_low ht r).trans
      (by
        rw [lowFilter_sq ht]
        have hu : 0 ≤ t * (r : ℝ) := mul_nonneg ht r.2
        exact inv_le_one_of_one_le₀ (by linarith [hu]))
  · unfold energyMultiplier
    exact mul_le_of_le_one_right (mul_nonneg ht r.2)
      (Real.exp_le_one_iff.mpr (by have hu : 0 ≤ t * (r : ℝ) := mul_nonneg ht r.2; linarith [hu]))

theorem energyMultiplier_symbol {t : ℝ} (ht : 0 ≤ t) :
    IsSymbol (fun r => (energyMultiplier t r : ℂ)) := by
  apply realSymbol (by unfold energyMultiplier; fun_prop) 1
  intro r
  rw [abs_of_nonneg (energyMultiplier_nonneg ht r)]
  exact (energyMultiplier_le_high ht r).trans (by rw [highFilter_sq ht]; exact min_le_left ..)

end SigmaModel.PointHeatProof


