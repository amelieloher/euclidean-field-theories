module

public import YMFlow.M3.Proofs.Kernels.FTCl
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# l.kernels, helper: transforms of rapidly decaying functions

If `φ` is smooth and `‖k‖^p‖D^qφ(k)‖` is integrable for all `p`, `q`, then `x ↦ ∫ e^{ik·x}φ(k) dk` is smooth and
in every class `S^{s,0}` (Mathlib's `VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- `x ↦ ∫ e^{ik·x}φ(k) dk`. -/
def ftC (φ : (Dir → ℝ) → ℂ) (x : Dir → ℝ) : ℂ := ∫ k, ek x k * φ k

/-- Smooth with integrable weighted derivatives of all orders. -/
def Rapid (φ : (Dir → ℝ) → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ p q : ℕ, Integrable fun k => ‖k‖ ^ p * ‖iteratedFDeriv ℝ q φ k‖

lemma ftC_eq (φ : (Dir → ℝ) → ℂ) :
    ftC φ = VectorFourier.fourierIntegral Real.fourierChar volume Lib.Taylor.Lb.toLinearMap₁₂ φ := by
  funext x
  rw [Lib.Taylor.fourierIntegral_Lb]
  simp only [ftC, ek, smul_eq_mul]

lemma Rapid.contDiff_ftC {φ : (Dir → ℝ) → ℂ} (h : Rapid φ) : ContDiff ℝ ∞ (ftC φ) := by
  rw [ftC_eq]
  exact VectorFourier.contDiff_fourierIntegral Lib.Taylor.Lb fun n _ => by simpa using h.2 n 0

lemma Rapid.decay {φ : (Dir → ℝ) → ℂ} (h : Rapid φ) (n q : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ n * ‖iteratedFDeriv ℝ q (ftC φ) x‖ ≤ C := by
  refine ⟨(2 * π) ^ n * ((2 * π * ‖Lib.Taylor.Lb‖) ^ q * (2 * q + 2) ^ n *
    ∑ p ∈ Finset.range (q + 1) ×ˢ Finset.range (n + 1),
      ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 φ v‖), fun x => ?_⟩
  obtain ⟨j, hj⟩ := Lib.Taylor.exists_norm_eq_abs x
  have hb := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (μ := volume) (K := ⊤) (N := ⊤)
    Lib.Taylor.Lb (f := φ) h.1 (fun k n _ _ => h.2 k n) (k := q) (n := n) le_top le_top (Pi.single j 1) x
  rw [← ftC_eq, Lib.Taylor.Lb_apply, Lib.Taylor.kdot_single, Pi.norm_single, norm_one, one_pow, one_mul, abs_mul,
    mul_pow, abs_neg, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), ← hj] at hb
  have h2 : (0 : ℝ) < ((2 * π)⁻¹) ^ n := by positivity
  rw [mul_assoc] at hb
  calc ‖x‖ ^ n * ‖iteratedFDeriv ℝ q (ftC φ) x‖
      = (2 * π) ^ n * (((2 * π)⁻¹) ^ n * (‖x‖ ^ n * ‖iteratedFDeriv ℝ q (ftC φ) x‖)) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- **The transform of a rapidly decaying function is in every class.** -/
lemma Rapid.isCl {φ : (Dir → ℝ) → ℂ} (h : Rapid φ) (s : ℝ) : IsCl s 0 (ftC φ) := by
  refine ⟨h.contDiff_ftC.contDiffOn, fun q => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (q : ℝ) - s ≤ n := exists_nat_ge _
  obtain ⟨C, hC⟩ := h.decay n q
  refine ⟨C * (4 : ℝ) ^ ((s - q) - -(n : ℝ)), fun x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  rw [iteratedFDerivWithin_Uo q (mem_Uo hx)]
  have h1 := hC x
  have h2 := wt_mono_s hx (show -(n : ℝ) ≤ s - q by linarith) 0
  simp only [wt, pow_zero, mul_one] at h2 ⊢
  have h3 : ‖iteratedFDeriv ℝ q (ftC φ) x‖ ≤ C * ‖x‖ ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h1
  have hC0 : 0 ≤ C := le_trans (by positivity) h1
  calc ‖iteratedFDeriv ℝ q (ftC φ) x‖ ≤ C * ‖x‖ ^ (-(n : ℝ)) := h3
    _ ≤ C * ((4 : ℝ) ^ ((s - q) - -(n : ℝ)) * ‖x‖ ^ (s - q)) := mul_le_mul_of_nonneg_left h2 hC0
    _ = _ := by ring

lemma eventually_zero_of_small {φ : (Dir → ℝ) → ℂ} (h0 : ∀ k, ‖k‖ < 1 / 4 → φ k = 0) {k : Dir → ℝ}
    (hk : ‖k‖ < 1 / 4) : φ =ᶠ[nhds k] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hk] with v hv
  exact h0 v hv

lemma pow_mul_wt_le {k : Dir → ℝ} (hk : 1 / 4 ≤ ‖k‖) (p q : ℕ) :
    ‖k‖ ^ p * wt (-(p + 5 : ℝ) - q) 0 k ≤ 4 ^ q * 5 ^ 5 * (1 + ‖k‖) ^ (-(5 : ℝ)) := by
  have hk0 : 0 < ‖k‖ := lt_of_lt_of_le (by norm_num) hk
  simp only [wt, pow_zero, mul_one]
  have e5 : (1 + ‖k‖) ^ (5 : ℝ) = (1 + ‖k‖) ^ (5 : ℕ) := by norm_cast
  rw [show (-(p + 5 : ℝ) - q) = -((p + 5 + q : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hk0.le,
    Real.rpow_neg (by positivity), Real.rpow_natCast, e5, pow_add, pow_add]
  have key : (1 + ‖k‖) ^ 5 ≤ 4 ^ q * 5 ^ 5 * (‖k‖ ^ 5 * ‖k‖ ^ q) := by
    have h1 : 1 + ‖k‖ ≤ 5 * ‖k‖ := by linarith
    have h2 : (1 : ℝ) ≤ 4 * ‖k‖ := by linarith
    calc (1 + ‖k‖) ^ 5 = (1 + ‖k‖) ^ 5 * 1 := by ring
      _ ≤ (5 * ‖k‖) ^ 5 * (4 * ‖k‖) ^ q := by gcongr; exact one_le_pow₀ h2
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have e : ‖k‖ ^ p * (‖k‖ ^ p * ‖k‖ ^ 5 * ‖k‖ ^ q)⁻¹ = 1 / (‖k‖ ^ 5 * ‖k‖ ^ q) := by
    field_simp
  rw [e, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- A function in every class at infinity (in the variable `k`) vanishing for `‖k‖ < 1/4` is rapidly
decaying. -/
lemma rapid_of_isCl {φ : (Dir → ℝ) → ℂ} (hφ : ∀ s, IsCl s 0 φ) (h0 : ∀ k, ‖k‖ < 1 / 4 → φ k = 0) :
    Rapid φ := by
  have hc : ContDiff ℝ ∞ φ := by
    refine contDiff_iff_contDiffAt.2 fun k => ?_
    rcases lt_or_ge ‖k‖ (1 / 4) with hk | hk
    · exact contDiffAt_const.congr_of_eventuallyEq (eventually_zero_of_small h0 hk)
    · exact (hφ 0).1.contDiffAt (isOpen_Uo.mem_nhds (mem_Uo hk))
  refine ⟨hc, fun p q => ?_⟩
  obtain ⟨C, hC0, hC⟩ := (hφ (-(p + 5 : ℝ))).bound
  have hi : Integrable fun k : Dir → ℝ => C q * (4 ^ q * 5 ^ 5) * (1 + ‖k‖) ^ (-(5 : ℝ)) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hi.mono' ?_ (ae_of_all _ fun k => ?_)
  · exact (((continuous_norm.pow p).mul
      (hc.continuous_iteratedFDeriv (le_infty' q)).norm)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    rcases lt_or_ge ‖k‖ (1 / 4) with hk | hk
    · rw [Lib.Taylor.iteratedFDeriv_eq_zero_of_eventually (eventually_zero_of_small h0 hk), norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (hC0 q) (by positivity)) (by positivity)
    · have h1 := hC q k hk
      rw [iteratedFDerivWithin_Uo q (mem_Uo hk)] at h1
      calc ‖k‖ ^ p * ‖iteratedFDeriv ℝ q φ k‖ ≤ ‖k‖ ^ p * (C q * wt (-(p + 5 : ℝ) - q) 0 k) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C q * (‖k‖ ^ p * wt (-(p + 5 : ℝ) - q) 0 k) := by ring
        _ ≤ C q * (4 ^ q * 5 ^ 5 * (1 + ‖k‖) ^ (-(5 : ℝ))) :=
            mul_le_mul_of_nonneg_left (pow_mul_wt_le hk p q) (hC0 q)
        _ = _ := by ring

end YMFlow.M3.Proofs.Kernels
