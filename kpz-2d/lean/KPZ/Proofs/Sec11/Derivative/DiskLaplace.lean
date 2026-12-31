module

public import KPZ.Proofs.Sec11.Derivative.DiskGeometry
public import KPZ.Proofs.Sec11.Derivative.DiskSandwich
import KPZ.Proofs.Sec11.Derivative.Laplace
import KPZ.Proofs.Sec11.Derivative.DiskCover

/-! # Upper and lower Laplace estimates in the rescaled disk -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- Only the central disk contributes inside the cutoff. The Gaussian upper
envelope bounds the total integral outside it. -/
public theorem disk_laplace_upper {l : ℝ≥0∞} {R A c L r V m e : ℝ} {a : Plane}
    (hR : 0 < R) (hA : 1 ≤ A) (hc : 0 < c) (hL : 0 ≤ L)
    (hside : R * (L + ‖a‖ + r) ≤ l.toReal) {f : Plane → ℝ}
    (hcentral : ∀ x ∈ Metric.ball a r, f x ≤ -m + e)
    (henv : ∀ x, f x ≤ V - c * ‖x‖ ^ 2) :
    ENNReal.ofReal (R ^ 2) *
        (∫⁻ x, (periodicDisk l R a r).indicator 1 (R • x) *
          ENNReal.ofReal (Real.exp (A * f x))) ≤
      ENNReal.ofReal (R ^ 2) *
        (volume (Metric.ball a r) * ENNReal.ofReal (Real.exp (A * (-m + e))) +
          ENNReal.ofReal (Real.exp (A * (V - c * L ^ 2 / 2))) *
            ENNReal.ofReal (∫ x : Plane, Real.exp (-(c / 2) * ‖x‖ ^ 2))) := by
  let g (x : Plane) := (periodicDisk l R a r).indicator 1 (R • x) *
    ENNReal.ofReal (Real.exp (A * f x))
  let C := Metric.ball a r
  let U := {x : Plane | L ≤ ‖x‖}
  let q (x : Plane) := ENNReal.ofReal (Real.exp (A * f x))
  let E := ENNReal.ofReal (Real.exp (A * (-m + e)))
  let B := ENNReal.ofReal (Real.exp (A * (V - c * L ^ 2 / 2))) *
    ENNReal.ofReal (∫ x : Plane, Real.exp (-(c / 2) * ‖x‖ ^ 2))
  have hC : MeasurableSet C := Metric.isOpen_ball.measurableSet
  have hU : MeasurableSet U := (isClosed_le continuous_const continuous_norm).measurableSet
  have hge : ∀ x, g x ≤ C.indicator (fun _ => E) x + U.indicator q x := by
    intro x
    by_cases hx : R • x ∈ periodicDisk l R a r
    · have hEq : g x = q x := by simp [g, hx, q]
      by_cases hcut : x ∈ U
      · rw [hEq, indicator_of_mem hcut]
        exact le_add_left le_rfl
      · have hxC := mem_central_disk_of_large_side hR hside
          (le_of_not_ge (show ¬ L ≤ ‖x‖ from hcut)) hx
        rw [hEq, indicator_of_notMem hcut, indicator_of_mem hxC, add_zero]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hcentral x hxC) (zero_le_one.trans hA)))
    · simp [g, hx]
  have hme : Measurable (C.indicator (fun _ => E)) := measurable_const.indicator hC
  change _ * (∫⁻ x, g x) ≤ ENNReal.ofReal (R ^ 2) * (volume C * E + B)
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∫⁻ x, C.indicator (fun _ => E) x + U.indicator q x := lintegral_mono hge
    _ = volume C * E + ∫⁻ x in U, q x := by
      rw [lintegral_add_left hme, lintegral_indicator hC, lintegral_indicator hU,
        setLIntegral_const, mul_comm E]
    _ ≤ _ := add_le_add_right (laplace_far_upper hA hc hL henv) _

/-- An interior Gaussian probe gives a lower bound from the rate on the
physical unit ball about its center. -/
public theorem disk_laplace_gaussian_lower {R A m : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (q : Plane) (f : Plane → ℝ) (hf : ∀ x ∈ Metric.ball q R⁻¹, m ≤ f x) :
    ENNReal.ofReal (Real.pi * Real.exp (-1 / 2) * Real.exp (A * m)) ≤
      ENNReal.ofReal (R ^ 2) *
        ∫⁻ x, gaussian (R • q) (R • x) * ENNReal.ofReal (Real.exp (A * f x)) :=
  gaussian_laplace_lower hR hA q f hf

/-- After controlling the two normalized test masses, the sandwich yields the
two logarithmic rate bounds. -/
public theorem disk_cost_bounds {A e m : ℝ} (hA : 0 < A) (he : 0 < e)
    (hlarge : Real.log 3 ≤ A * e) {D U L J : ℝ≥0∞} (hD : 0 < D) (hDt : D ≠ ⊤)
    (hU : U ≤ ENNReal.ofReal (Real.exp (-(A * (m - 3 * e)))))
    (hL : ENNReal.ofReal (Real.exp (-(A * (m + 4 * e)))) ≤ L)
    (hJ : J ≤ ENNReal.ofReal (Real.exp (-(A * (m + 5 * e)))) / 2)
    (hup : D ≤ U + U + J) (hlo : L ≤ D + J) :
    |(-Real.log D.toReal) / A - m| ≤ 5 * e := by
  have hhalf (X : ℝ≥0∞) : X / 2 ≤ X := by
    simpa only [div_eq_mul_inv, mul_one] using
      (mul_le_mul' (le_rfl : X ≤ X) (show (2 : ℝ≥0∞)⁻¹ ≤ 1 by norm_num))
  have hJ' : J ≤ ENNReal.ofReal (Real.exp (-(A * (m - 3 * e)))) := by
    exact hJ.trans ((hhalf _).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hA.le)))))
  have hu : D ≤ ENNReal.ofReal (Real.exp (-(A * (m - 4 * e)))) := by
    have hu' := hup.trans (add_le_add (add_le_add hU hU) hJ')
    have hreal : (3 : ℝ) * Real.exp (-(A * (m - 3 * e))) ≤ Real.exp (-(A * (m - 4 * e))) := by
      conv_lhs => arg 1; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hlarge]
    refine hu'.trans ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    convert hreal using 1
    ring
  have hl : ENNReal.ofReal (Real.exp (-(A * (m + 5 * e)))) ≤ D := by
    let x := Real.exp (-(A * (m + 5 * e)))
    have hx : 0 < x := Real.exp_pos _
    have hxD : x ≤ D.toReal := by
      have hJt : J ≠ ⊤ := ne_of_lt (hJ.trans_lt (lt_of_le_of_lt
        (hhalf _) ENNReal.ofReal_lt_top))
      have hJr : J.toReal ≤ x / 2 := by
        have hreal := ENNReal.toReal_mono ((hhalf (ENNReal.ofReal x)).trans_lt
          ENNReal.ofReal_lt_top).ne hJ
        rw [← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.toReal_ofReal (by positivity)] at hreal
        exact hreal
      have hLr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hDt, hJt⟩) (hL.trans hlo)
      rw [ENNReal.toReal_add hDt hJt, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hLr
      have hlog : Real.log (3 : ℝ) ≤ A * e := hlarge
      have hxL : 2 * x ≤ Real.exp (-(A * (m + 4 * e))) := by
        have hh : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
        dsimp [x]
        conv_lhs => arg 1; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hh, hlog]
      linarith only [hLr, hJr, hxL, hx]
    exact (ENNReal.ofReal_le_ofReal hxD).trans_eq (ENNReal.ofReal_toReal hDt)
  have hDtpos := ENNReal.toReal_pos hD.ne' hDt
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  have h₂ := ENNReal.toReal_mono hDt hl
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h₁ h₂
  have h₁' := Real.log_le_log hDtpos h₁
  have h₂' := Real.log_le_log (Real.exp_pos _) h₂
  rw [Real.log_exp] at h₁' h₂'
  refine abs_le.2 ⟨?_, ?_⟩
  · have hh : m - 4 * e ≤ (-Real.log D.toReal) / A :=
      (le_div_iff₀ hA).2 (by linarith only [h₁'])
    linarith
  · have hh : (-Real.log D.toReal) / A ≤ m + 5 * e :=
      (div_le_iff₀ hA).2 (by linarith only [h₂'])
    linarith

end KPZ.DerivativeProof
