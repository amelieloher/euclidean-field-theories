module

public import KPZ.Defs.Plane
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Bridge

/-!
# The Gaussian integral of Step 1 of the proof of Lemma 6.2

Source: `paper-shf/sections/06-fluctuations.tex:108-113`: "As in Section 6.2, by
`(|y|/𝔯)^{1/2} ≤ (|x|/𝔯)^{1/2} + (|y-x|/𝔯)^{1/2}` and Young's inequality,
`G_{-1,T+1}(x,y) ≤ γ(T+2) + (Σ + CΣ^{4/3})A + |x|²/(4T) + |y-x|²/(8T)`, and for `T ≥ 2` the
integrals `∫ p_{T-1}(x) e^{|x|²/(4T)} dx` and `∫ p_{T+2}(z) e^{|z|²/(8T)} dz` are at most `2`."

Lean form (`lintegral_gauss_le`): with the exponent `α = 1` of the supremum (instead of `1/2`),
`|g(x,y) - c| ≤ S(1 + |x|/𝔯 + |y|/𝔯)` and `𝔯² = (T+2)A` give
`g(x,y) ≤ c + S + 5S²/A + |x|²/(4(T-1)) + |y-x|²/(4(T+2))` (Young with a square), and the two
Gaussian integrals are exactly `2` (`TheoremCProof.heatKernel_mul_exp` with `c = 2`). So
`∬ p_{T-1}(x) p_{T+2}(y-x) e^{g(x,y)} ≤ 4 e^{c + S + 5S²/A}`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

public section

/-- `∫ p_σ(y - m) e^{|y-m|²/(4σ)} dy = 2`. -/
theorem lintegral_heat_exp {σ : ℝ} (hσ : 0 < σ) (m : Plane) :
    ∫⁻ y, ENNReal.ofReal (heatKernel σ (y - m) * Real.exp (‖y - m‖ ^ 2 / (4 * σ))) = 2 := by
  have he : ∀ y : Plane, heatKernel σ (y - m) * Real.exp (‖y - m‖ ^ 2 / (4 * σ)) =
      2 * heatKernel (2 * σ) (y - m) := by
    intro y
    have h := TheoremCProof.heatKernel_mul_exp hσ 2 (by norm_num) (y - m)
    rw [show 2 * ‖y - m‖ ^ 2 / (8 * σ) = ‖y - m‖ ^ 2 / (4 * σ) by field_simp; ring] at h
    rw [h, show 4 * σ / (4 - 2) = 2 * σ by ring]
    norm_num
  simp_rw [he]
  have hm : Measurable fun y : Plane => ENNReal.ofReal (heatKernel (2 * σ) (y - m)) :=
    (measurable_ofReal_heatKernel _).comp (measurable_id.sub_const m)
  simp_rw [ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2)]
  rw [lintegral_const_mul _ hm, lintegral_heatKernel_sub_right (by positivity), mul_one]
  norm_num

/-- **Young's inequality with a square**: `g ≤ c + S + 5S²/A + |x|²/(4(T-1)) + |y-x|²/(4(T+2))`. -/
theorem young_split {g : Plane → Plane → ℝ} {c S r A T : ℝ} (hS : 0 ≤ S) (hr : 0 < r)
    (hT : 2 ≤ T) (hA : 0 < A) (hr2 : r ^ 2 = (T + 2) * A)
    (hg : ∀ x y, g x y ≤ c + S * (1 + ‖x‖ / r + ‖y‖ / r)) (x y : Plane) :
    g x y ≤ (c + S + 5 * S ^ 2 / A) + ‖x‖ ^ 2 / (4 * (T - 1)) +
      ‖y - x‖ ^ 2 / (4 * (T + 2)) := by
  set a := S / r with ha
  have ha0 : 0 ≤ a := div_nonneg hS hr.le
  have hny : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
    calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have h1 : g x y ≤ c + S + 2 * a * ‖x‖ + a * ‖y - x‖ := by
    have := hg x y
    have e : S * (1 + ‖x‖ / r + ‖y‖ / r) = S + a * ‖x‖ + a * ‖y‖ := by
      simp only [ha]; field_simp
    rw [e] at this
    nlinarith [mul_le_mul_of_nonneg_left hny ha0]
  have hT1 : 0 < T - 1 := by linarith
  have hT2 : 0 < T + 2 := by linarith
  have y1 : 2 * a * ‖x‖ ≤ ‖x‖ ^ 2 / (4 * (T - 1)) + 4 * (T - 1) * a ^ 2 := by
    have key : ‖x‖ ^ 2 / (4 * (T - 1)) + 4 * (T - 1) * a ^ 2 - 2 * a * ‖x‖ =
        (‖x‖ - 4 * (T - 1) * a) ^ 2 / (4 * (T - 1)) := by
      field_simp; ring
    have : 0 ≤ (‖x‖ - 4 * (T - 1) * a) ^ 2 / (4 * (T - 1)) := by positivity
    linarith
  have y2 : a * ‖y - x‖ ≤ ‖y - x‖ ^ 2 / (4 * (T + 2)) + (T + 2) * a ^ 2 := by
    have key : ‖y - x‖ ^ 2 / (4 * (T + 2)) + (T + 2) * a ^ 2 - a * ‖y - x‖ =
        (‖y - x‖ - 2 * (T + 2) * a) ^ 2 / (4 * (T + 2)) := by
      field_simp; ring
    have : 0 ≤ (‖y - x‖ - 2 * (T + 2) * a) ^ 2 / (4 * (T + 2)) := by positivity
    linarith
  have ha2 : (T + 2) * a ^ 2 = S ^ 2 / A := by
    simp only [ha]; rw [div_pow, hr2]; field_simp
  have h3 : 4 * (T - 1) * a ^ 2 + (T + 2) * a ^ 2 ≤ 5 * S ^ 2 / A := by
    have : 4 * (T - 1) * a ^ 2 ≤ 4 * ((T + 2) * a ^ 2) := by nlinarith [sq_nonneg a]
    have e : 5 * S ^ 2 / A = 5 * (S ^ 2 / A) := by ring
    rw [e, ← ha2]; linarith
  linarith

/-- **The Gaussian integral of Step 1**:
`∬ p_{T-1}(x) p_{T+2}(y-x) e^{g(x,y)} ≤ 4 e^{c + S + 5S²/A}`. -/
theorem lintegral_gauss_le {g : Plane → Plane → ℝ} {c S r A T : ℝ} (hS : 0 ≤ S) (hr : 0 < r)
    (hT : 2 ≤ T) (hA : 0 < A) (hr2 : r ^ 2 = (T + 2) * A)
    (hg : ∀ x y, g x y ≤ c + S * (1 + ‖x‖ / r + ‖y‖ / r)) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (heatKernel (T - 1) x) *
        (ENNReal.ofReal (heatKernel (T + 2) (y - x)) * ENNReal.ofReal (Real.exp (g x y))) ≤
      ENNReal.ofReal (4 * Real.exp (c + S + 5 * S ^ 2 / A)) := by
  set K := Real.exp (c + S + 5 * S ^ 2 / A)
  have hT1 : 0 < T - 1 := by linarith
  have hT2 : 0 < T + 2 := by linarith
  have hpt : ∀ x y : Plane, ENNReal.ofReal (heatKernel (T - 1) x) *
      (ENNReal.ofReal (heatKernel (T + 2) (y - x)) * ENNReal.ofReal (Real.exp (g x y))) ≤
      ENNReal.ofReal K * (ENNReal.ofReal (heatKernel (T - 1) (x - 0) *
        Real.exp (‖x - 0‖ ^ 2 / (4 * (T - 1)))) *
        ENNReal.ofReal (heatKernel (T + 2) (y - x) *
          Real.exp (‖y - x‖ ^ 2 / (4 * (T + 2))))) := by
    intro x y
    have h1 := (Foundations.HeightHeat.kernel_pos hT1 x).le
    have h2 := (Foundations.HeightHeat.kernel_pos hT2 (y - x)).le
    rw [sub_zero]
    have hy := young_split hS hr hT hA hr2 hg x y
    have he : Real.exp (g x y) ≤ K * Real.exp (‖x‖ ^ 2 / (4 * (T - 1))) *
        Real.exp (‖y - x‖ ^ 2 / (4 * (T + 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 hy
    calc ENNReal.ofReal (heatKernel (T - 1) x) *
          (ENNReal.ofReal (heatKernel (T + 2) (y - x)) * ENNReal.ofReal (Real.exp (g x y)))
        = ENNReal.ofReal (heatKernel (T - 1) x * (heatKernel (T + 2) (y - x) *
            Real.exp (g x y))) := by
          rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2]
      _ ≤ ENNReal.ofReal (K * ((heatKernel (T - 1) x * Real.exp (‖x‖ ^ 2 / (4 * (T - 1)))) *
            (heatKernel (T + 2) (y - x) * Real.exp (‖y - x‖ ^ 2 / (4 * (T + 2)))))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc heatKernel (T - 1) x * (heatKernel (T + 2) (y - x) * Real.exp (g x y))
              ≤ heatKernel (T - 1) x * (heatKernel (T + 2) (y - x) * (K *
                Real.exp (‖x‖ ^ 2 / (4 * (T - 1))) *
                Real.exp (‖y - x‖ ^ 2 / (4 * (T + 2))))) := by gcongr
            _ = _ := by ring
      _ = _ := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal K * (ENNReal.ofReal (heatKernel (T - 1) (x - 0) *
        Real.exp (‖x - 0‖ ^ 2 / (4 * (T - 1)))) *
        ENNReal.ofReal (heatKernel (T + 2) (y - x) *
          Real.exp (‖y - x‖ ^ 2 / (4 * (T + 2))))) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ENNReal.ofReal K * 2 * 2 := by
        have hmy : ∀ x : Plane, Measurable fun y : Plane => ENNReal.ofReal
            (heatKernel (T + 2) (y - x) * Real.exp (‖y - x‖ ^ 2 / (4 * (T + 2)))) := by
          intro x
          refine ENNReal.measurable_ofReal.comp ?_
          unfold heatKernel
          fun_prop
        have hmx : Measurable fun x : Plane => ENNReal.ofReal
            (heatKernel (T - 1) (x - 0) * Real.exp (‖x - 0‖ ^ 2 / (4 * (T - 1)))) := by
          refine ENNReal.measurable_ofReal.comp ?_
          unfold heatKernel
          fun_prop
        simp_rw [← mul_assoc]
        have hin : ∀ x : Plane, ∫⁻ y, ENNReal.ofReal K * ENNReal.ofReal (heatKernel (T - 1)
            (x - 0) * Real.exp (‖x - 0‖ ^ 2 / (4 * (T - 1)))) * ENNReal.ofReal
            (heatKernel (T + 2) (y - x) * Real.exp (‖y - x‖ ^ 2 / (4 * (T + 2)))) =
            ENNReal.ofReal K * ENNReal.ofReal (heatKernel (T - 1) (x - 0) *
              Real.exp (‖x - 0‖ ^ 2 / (4 * (T - 1)))) * 2 := by
          intro x
          rw [lintegral_const_mul _ (hmy x), lintegral_heat_exp hT2 x]
        simp_rw [hin]
        rw [lintegral_mul_const _ (hmx.const_mul _), lintegral_const_mul _ hmx,
          lintegral_heat_exp hT1 0]
    _ = ENNReal.ofReal (4 * K) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_assoc, mul_comm]
        congr 1
        rw [show (4 : ℝ) = 2 * 2 by norm_num, ENNReal.ofReal_mul (by norm_num)]
        simp

end

end KPZ.SHF.DiskMassProof
