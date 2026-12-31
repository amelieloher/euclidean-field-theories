module

public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec08.MomentKernels.Relative
import KPZ.Proofs.Sec08.Resolvent.HeatKernel

/-!
# The scalar margin up to time four

A change of spatial units by two and time units by four lets the same scalar
margin cover every row in Step 4 of the proof of Lemma 8.4.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

private noncomputable def moments_lattice_half_equiv (l : ℝ≥0∞) : lattice l ≃ lattice (l / 2) := by
  have hlen : (l / 2).toReal = l.toReal / 2 := by rw [ENNReal.toReal_div]; norm_num
  have toHalf (β : lattice l) : (1 / 2 : ℝ) • (β : Plane) ∈ lattice (l / 2) := by
    obtain ⟨m, hm⟩ := β.2
    refine ⟨m, ?_⟩
    rw [← hm, smul_smul, hlen]
    ring_nf
  have toDouble (β : lattice (l / 2)) : (2 : ℝ) • (β : Plane) ∈ lattice l := by
    obtain ⟨m, hm⟩ := β.2
    refine ⟨m, ?_⟩
    rw [← hm, smul_smul, hlen]
    ring_nf
  exact
    { toFun := fun β => ⟨(1 / 2 : ℝ) • (β : Plane), toHalf β⟩
      invFun := fun β => ⟨(2 : ℝ) • (β : Plane), toDouble β⟩
      left_inv := fun β => Subtype.ext (by
        change (2 : ℝ) • ((1 / 2 : ℝ) • (β : Plane)) = β
        rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul])
      right_inv := fun β => Subtype.ext (by
        change (1 / 2 : ℝ) • ((2 : ℝ) • (β : Plane)) = β
        rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]) }

private theorem moments_heat_half (s : ℝ) (x : Plane) :
    heatKernel (2 * s) ((1 / 2 : ℝ) • x) = 4 * heatKernel (2 * (4 * s)) x := by
  unfold heatKernel
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have he : -((1 / 2 : ℝ) * ‖x‖) ^ 2 / (2 * (2 * s)) =
      -‖x‖ ^ 2 / (2 * (2 * (4 * s))) := by
    by_cases h : s = 0
    · simp [h]
    · field_simp
      ring
  have hfac : (2 * Real.pi * (2 * s))⁻¹ =
      4 * (2 * Real.pi * (2 * (4 * s)))⁻¹ := by
    by_cases h : s = 0
    · simp [h]
    · field_simp
  rw [he, hfac, mul_assoc]

private theorem moments_heat_half_zero (l : ℝ≥0∞) (s : ℝ) :
    periodize (l / 2) (heatKernel (2 * s)) 0 = 4 * periodize l (heatKernel (2 * (4 * s))) 0 := by
  let e := moments_lattice_half_equiv l
  unfold periodize
  rw [← e.tsum_eq (fun β => heatKernel (2 * s) (0 - β)), ← tsum_mul_left]
  apply tsum_congr
  intro β
  change heatKernel (2 * s) (0 - (1 / 2 : ℝ) • (β : Plane)) =
    4 * heatKernel (2 * (4 * s)) (0 - β)
  rw [zero_sub, zero_sub, ← smul_neg, moments_heat_half]

private theorem moments_autocorr_half_zero (η : Mollifier) (d : ℝ) :
    rescale (d / 2) η.autocorr 0 = 4 * rescale d η.autocorr 0 := by
  simp only [rescale, smul_zero, div_pow]
  by_cases h : d = 0
  · simp [h]
  · field_simp
    ring

/-- The diagonal heat envelope at the first interaction. -/
@[expose] public noncomputable def moments_rowEnvelope (η : Mollifier)
    (d : ℝ) (l : ℝ≥0∞) (s : ℝ) : ℝ :=
  min (rescale d η.autocorr 0) (periodize l (heatKernel (2 * s)) 0)

private theorem moments_rowEnvelope_half (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (s : ℝ) :
    moments_rowEnvelope η (d / 2) (l / 2) s = 4 * moments_rowEnvelope η d l (4 * s) := by
  rw [moments_rowEnvelope, moments_rowEnvelope, moments_autocorr_half_zero,
    moments_heat_half_zero, mul_min_of_nonneg _ _ (by norm_num)]

private theorem moments_lintegral_Ioo_quadruple (F : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ s in Ioo 0 (t / 4), F (4 * s)) =
      (4 : ℝ≥0∞)⁻¹ * ∫⁻ s in Ioo 0 t, F s := by
  have hd := moments_lintegral_Ioo_double (fun s => F (2 * s)) (t / 4)
  have he := moments_lintegral_Ioo_double F (2 * (t / 4))
  rw [he, ← mul_assoc] at hd
  have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by norm_num)]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  simpa only [show ∀ s : ℝ, 2 * (2 * s) = 4 * s by intro; ring,
    show (4 : ℝ) * (t / 4) = t by ring, h4] using hd

public theorem moments_row_margin (h1 : ResolventMargin.Stmt)
    (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ lam c : ℝ, 0 < lam ∧ 0 < c ∧ c ≤ (2 * C₀)⁻¹ ∧
    ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ t : ℝ, 0 < t → t ≤ 4 →
        (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-lam * s) *
          moments_rowEnvelope η d l s * Real.sqrt (t / (t - s)))) ≤ ENNReal.ofReal (1 / v - c) := by
  let C₁ := C₀ + Real.log 2 / (2 * Real.pi)
  have hC₁ : 1 ≤ C₁ := hC₀.trans (le_add_of_nonneg_right (by
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)))
  obtain ⟨lam, c, hlam, hc, h⟩ := h1 η C₁ hC₁
  refine ⟨lam / 4, min c (2 * C₀)⁻¹, by linarith, lt_min hc (by have := zero_lt_one.trans_le hC₀; positivity),
    min_le_right _ _, ?_⟩
  intro d v hw l hl hdl t ht ht₄
  have hw' : Window C₁ (d / 2) v := hw.div_left_of_le_two (by norm_num) le_rfl
  have hl' : 4 ≤ l / 2 := by
    apply (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr
    norm_num
    exact hl
  have hdl' : ENNReal.ofReal (d / 2) ≤ l / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    exact ENNReal.div_le_div_right hdl _
  have hb := (h (d / 2) v hw' (l / 2) hl' hdl').2 (t / 4) (by positivity)
    (by linarith)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (sub_le_sub_left (min_le_left _ _) _))
  let F (s : ℝ) := ENNReal.ofReal (Real.exp (-(lam / 4) * s) *
    moments_rowEnvelope η d l s * Real.sqrt (t / (t - s)))
  have he (s : ℝ) :
      ENNReal.ofReal (Real.exp (-lam * s) * moments_rowEnvelope η (d / 2) (l / 2) s *
        Real.sqrt ((t / 4) / (t / 4 - s))) = (4 : ℝ≥0∞) * F (4 * s) := by
    have hratio : (t / 4) / (t / 4 - s) = t / (t - 4 * s) := by
      rw [show t / 4 - s = (t - 4 * s) / 4 by ring, div_div_div_cancel_right₀ (by norm_num)]
    rw [moments_rowEnvelope_half, hratio]
    unfold F
    rw [show -(lam / 4) * (4 * s) = -lam * s by ring, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  change (∫⁻ s in Ioo 0 (t / 4), ENNReal.ofReal (Real.exp (-lam * s) *
    moments_rowEnvelope η (d / 2) (l / 2) s * Real.sqrt ((t / 4) / (t / 4 - s)))) ≤ _ at hb
  simp_rw [he] at hb
  rw [lintegral_const_mul' _ _ (by norm_num), moments_lintegral_Ioo_quadruple, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at hb
  exact hb

end KPZ
