module

public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Weak.TwoPoints.Limit.Fourier
import KPZ.Proofs.Sec08.Resolvent.GaussianSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Paper 1, Remark 6.7: bounds on the periodised heat kernel from its Fourier series

With `F_l(t) = l⁻² ∑_m |k_m|² e^{-t |k_m|²/2}` (`curv l t`):
`|p^l_t(x) - p^l_t(0)| ≤ |x|²/2 · F_l(t)`, `0 ≤ p^l_t(0) - p^l_{t+c}(0) ≤ c/2 · F_l(t)`, `F_l` is
antitone, and `F_l(t) ≤ 12/t²` for every side `l`. These are the bounds that make the
four kernels of `(e.ex.a)` cancel to order `σ⁻²` uniformly in `l` (the constant mode `l⁻²`
of the four kernels cancels: `1 - 2 - 2 + 3 = 0`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Weak.TwoPoints.LimitAux

/-- The terms of `F_l(t)`. -/
noncomputable def curvTerm (l : ℝ≥0∞) (t : ℝ) (m : Fin 2 → ℤ) : ℝ :=
  (l.toReal ^ 2)⁻¹ * ‖angularFrequency l m‖ ^ 2 * Real.exp (-t * ‖angularFrequency l m‖ ^ 2 / 2)

/-- `F_l(t) = l⁻² ∑_m |k_m|² e^{-t |k_m|²/2}`. -/
noncomputable def curv (l : ℝ≥0∞) (t : ℝ) : ℝ := ∑' m, curvTerm l t m

/-- `u e^{-su} ≤ 1/s`. -/
theorem mul_exp_neg_le {s u : ℝ} (hs : 0 < s) : u * Real.exp (-(s * u)) ≤ s⁻¹ := by
  have h := Real.add_one_le_exp (s * u)
  have hpos := Real.exp_pos (s * u)
  rw [Real.exp_neg, mul_inv_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hs]
  nlinarith

theorem abs_le_of_hasSum {f g : (Fin 2 → ℤ) → ℝ} {A B : ℝ} (hf : HasSum f A) (hg : HasSum g B)
    (h : ∀ m, |f m| ≤ g m) : |A| ≤ B := by
  refine abs_le.2 ⟨?_, hasSum_le (fun m => (le_abs_self _).trans (h m)) hf hg⟩
  have := hasSum_le (fun m => neg_le_of_abs_le (h m)) hg.neg hf
  linarith

theorem curvTerm_nonneg (l : ℝ≥0∞) (t : ℝ) (m : Fin 2 → ℤ) : 0 ≤ curvTerm l t m := by
  unfold curvTerm
  positivity

theorem summable_curvTerm {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {t : ℝ} (ht : 0 < t) :
    Summable (curvTerm l t) := by
  refine Summable.of_nonneg_of_le (curvTerm_nonneg l t) (fun m => ?_)
    (((summable_heat_weight hl (half_pos ht)).mul_left ((l.toReal ^ 2)⁻¹ * (t / 4)⁻¹)))
  set v := ‖angularFrequency l m‖ ^ 2
  have hv : 0 ≤ v := sq_nonneg _
  have he : Real.exp (-t * v / 2) = Real.exp (-((t / 4) * v)) * Real.exp (-(t / 2) * v / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hb := mul_exp_neg_le (u := v) (by positivity : 0 < t / 4)
  unfold curvTerm
  rw [he]
  calc (l.toReal ^ 2)⁻¹ * v * (Real.exp (-((t / 4) * v)) * Real.exp (-(t / 2) * v / 2))
      = (l.toReal ^ 2)⁻¹ * (v * Real.exp (-((t / 4) * v))) * Real.exp (-(t / 2) * v / 2) := by
        ring
    _ ≤ (l.toReal ^ 2)⁻¹ * (t / 4)⁻¹ * Real.exp (-(t / 2) * v / 2) := by gcongr

private theorem hasSum_heat_zero {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : Fin 2 → ℤ => (l.toReal ^ 2)⁻¹ *
        Real.exp (-t * ‖angularFrequency l m‖ ^ 2 / 2))
      (periodize l (heatKernel t) 0) := by
  have h := hasSum_periodize_heat hl hlt ht 0
  simpa only [inner_zero_right, Real.cos_zero, mul_one] using h

/-- `|p^l_t(x) - p^l_t(0)| ≤ |x|²/2 · F_l(t)`. -/
theorem abs_periodize_heat_sub_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t)
    (x : Plane) :
    |periodize l (heatKernel t) x - periodize l (heatKernel t) 0| ≤ ‖x‖ ^ 2 / 2 * curv l t := by
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have h := (hasSum_periodize_heat hl hlt ht x).sub (hasSum_heat_zero hl hlt ht)
  have hg := ((summable_curvTerm ha ht).hasSum).mul_left (‖x‖ ^ 2 / 2)
  refine abs_le_of_hasSum h hg fun m => ?_
  set k := angularFrequency l m
  set T := (l.toReal ^ 2)⁻¹ * Real.exp (-t * ‖k‖ ^ 2 / 2)
  have hT : 0 ≤ T := by positivity
  have hcos : |Real.cos ⟪k, x⟫_ℝ - 1| ≤ ‖k‖ ^ 2 * ‖x‖ ^ 2 / 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ⟪k, x⟫_ℝ)
    have h2 := Real.cos_le_one ⟪k, x⟫_ℝ
    have h3 : ⟪k, x⟫_ℝ ^ 2 ≤ ‖k‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm k x) 2
    rw [abs_le]
    constructor <;> linarith
  calc |T * Real.cos ⟪k, x⟫_ℝ - T| = T * |Real.cos ⟪k, x⟫_ℝ - 1| := by
        rw [show T * Real.cos ⟪k, x⟫_ℝ - T = T * (Real.cos ⟪k, x⟫_ℝ - 1) by ring, abs_mul,
          abs_of_nonneg hT]
    _ ≤ T * (‖k‖ ^ 2 * ‖x‖ ^ 2 / 2) := by gcongr
    _ = ‖x‖ ^ 2 / 2 * curvTerm l t m := by
        simp only [curvTerm, T, k]
        ring

/-- `0 ≤ p^l_t(0) - p^l_{t+c}(0) ≤ c/2 · F_l(t)`. -/
theorem periodize_heat_zero_sub_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t c : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) :
    0 ≤ periodize l (heatKernel t) 0 - periodize l (heatKernel (t + c)) 0 ∧
      periodize l (heatKernel t) 0 - periodize l (heatKernel (t + c)) 0 ≤ c / 2 * curv l t := by
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have h := (hasSum_heat_zero hl hlt ht).sub (hasSum_heat_zero hl hlt (add_pos_of_pos_of_nonneg ht hc))
  have hg := ((summable_curvTerm ha ht).hasSum).mul_left (c / 2)
  have hterm (m : Fin 2 → ℤ) :
      0 ≤ (l.toReal ^ 2)⁻¹ * Real.exp (-t * ‖angularFrequency l m‖ ^ 2 / 2) -
        (l.toReal ^ 2)⁻¹ * Real.exp (-(t + c) * ‖angularFrequency l m‖ ^ 2 / 2) ∧
      (l.toReal ^ 2)⁻¹ * Real.exp (-t * ‖angularFrequency l m‖ ^ 2 / 2) -
        (l.toReal ^ 2)⁻¹ * Real.exp (-(t + c) * ‖angularFrequency l m‖ ^ 2 / 2) ≤
        c / 2 * curvTerm l t m := by
    set v := ‖angularFrequency l m‖ ^ 2
    have hv : 0 ≤ v := sq_nonneg _
    have he : Real.exp (-(t + c) * v / 2) = Real.exp (-t * v / 2) * Real.exp (-(c * v / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : Real.exp (-(c * v / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ c * v / 2 := by positivity
      linarith)
    have h2 : 1 - c * v / 2 ≤ Real.exp (-(c * v / 2)) := by
      linarith [Real.add_one_le_exp (-(c * v / 2))]
    have hE : 0 ≤ (l.toReal ^ 2)⁻¹ * Real.exp (-t * v / 2) := by positivity
    rw [he]
    unfold curvTerm
    constructor
    · nlinarith
    · nlinarith
  exact ⟨hasSum_le (fun m => (hterm m).1) hasSum_zero h,
    hasSum_le (fun m => (hterm m).2) h hg⟩

/-- `F_l` is antitone. -/
theorem curv_antitone {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    curv l (t + c) ≤ curv l t := by
  refine (summable_curvTerm hl (add_pos_of_pos_of_nonneg ht hc)).tsum_le_tsum (fun m => ?_)
    (summable_curvTerm hl ht)
  unfold curvTerm
  gcongr
  nlinarith [sq_nonneg ‖angularFrequency l m‖]

/-- A nonzero frequency has `|k_m|² ≥ (2π/l)²`. -/
private theorem frequency_sq_ge (l : ℝ≥0∞) (m : Fin 2 → ℤ)
    (hm : ‖angularFrequency l m‖ ^ 2 ≠ 0) :
    (2 * Real.pi / l.toReal) ^ 2 ≤ ‖angularFrequency l m‖ ^ 2 := by
  rw [norm_frequency_sq] at hm ⊢
  have hN : (1 : ℝ) ≤ (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 := by
    have hz : ((m 0 ^ 2 + m 1 ^ 2 : ℤ) : ℝ) = (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 := by push_cast; ring
    have hne : (m 0 ^ 2 + m 1 ^ 2 : ℤ) ≠ 0 := by
      intro h0
      apply hm
      rw [← hz, h0, Int.cast_zero, mul_zero]
    have hnn : (0 : ℤ) ≤ m 0 ^ 2 + m 1 ^ 2 := by positivity
    rw [← hz]
    exact_mod_cast (show (1 : ℤ) ≤ m 0 ^ 2 + m 1 ^ 2 by omega)
  nlinarith [sq_nonneg (2 * Real.pi / l.toReal)]

/-- **`F_l(t) ≤ 12/t²`**, uniformly in the side `l`. -/
theorem curv_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t) :
    curv l t ≤ 12 / t ^ 2 := by
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne)
  set a := l.toReal
  set κ := (2 * Real.pi / a) ^ 2 with hκ
  set u := t * κ / 8 with hu
  have hπ := Real.pi_gt_three
  have hκ0 : 0 < κ := by positivity
  have hu0 : 0 < u := by positivity
  -- termwise: `l⁻² v e^{-tv/2} ≤ (4/t) e^{-u} l⁻² e^{-(t/4) v/2}`
  have hterm (m : Fin 2 → ℤ) : curvTerm l t m ≤ 4 / t * Real.exp (-u) *
      ((a ^ 2)⁻¹ * Real.exp (-(t / 4) * ‖angularFrequency l m‖ ^ 2 / 2)) := by
    set v := ‖angularFrequency l m‖ ^ 2 with hvdef
    have hv : 0 ≤ v := sq_nonneg _
    unfold curvTerm
    rw [← hvdef]
    by_cases hv0 : v = 0
    · rw [hv0]
      simp only [mul_zero, zero_mul]
      positivity
    have hvκ : κ ≤ v := frequency_sq_ge l m hv0
    have he : Real.exp (-t * v / 2) =
        Real.exp (-((t / 4) * v)) * Real.exp (-(t * v / 8)) * Real.exp (-(t / 4) * v / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h1 := mul_exp_neg_le (u := v) (by positivity : 0 < t / 4)
    have h2 : Real.exp (-(t * v / 8)) ≤ Real.exp (-u) := by
      rw [Real.exp_le_exp, hu]
      have : t * κ ≤ t * v := mul_le_mul_of_nonneg_left hvκ ht.le
      linarith
    rw [he]
    have hA : 0 ≤ (a ^ 2)⁻¹ := by positivity
    have hE : 0 ≤ Real.exp (-(t / 4) * v / 2) := (Real.exp_pos _).le
    calc (a ^ 2)⁻¹ * v * (Real.exp (-((t / 4) * v)) * Real.exp (-(t * v / 8)) *
          Real.exp (-(t / 4) * v / 2))
        = (v * Real.exp (-((t / 4) * v))) * Real.exp (-(t * v / 8)) *
          ((a ^ 2)⁻¹ * Real.exp (-(t / 4) * v / 2)) := by ring
      _ ≤ (t / 4)⁻¹ * Real.exp (-u) * ((a ^ 2)⁻¹ * Real.exp (-(t / 4) * v / 2)) := by
          gcongr
      _ = 4 / t * Real.exp (-u) * ((a ^ 2)⁻¹ * Real.exp (-(t / 4) * v / 2)) := by
          rw [inv_div]
  have hsum := ((hasSum_heat_zero hl hlt (by positivity : 0 < t / 4)).mul_left
    (4 / t * Real.exp (-u)))
  have hF : curv l t ≤ 4 / t * Real.exp (-u) * periodize l (heatKernel (t / 4)) 0 :=
    hasSum_le hterm (summable_curvTerm ha.ne' ht).hasSum hsum
  -- the heat kernel at the origin
  have hq := resolvent_periodize_heat_zero_le ha.ne' (by positivity : 0 < t / 8)
  rw [show 2 * (t / 8) = t / 4 by ring] at hq
  set r := Real.sqrt (Real.pi * (t / 8)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = Real.pi * (t / 8) := Real.sq_sqrt (by positivity)
  have hamgm : 1 / (a * r) ≤ (1 / a ^ 2 + 1 / (Real.pi * (t / 8))) / 2 := by
    rw [← hr2]
    have : 0 ≤ (1 / a - 1 / r) ^ 2 := sq_nonneg _
    have e1 : 1 / (a * r) = (1 / a) * (1 / r) := by rw [one_div_mul_one_div]
    have e2 : 1 / a ^ 2 = (1 / a) ^ 2 := by rw [one_div_pow]
    have e3 : 1 / r ^ 2 = (1 / r) ^ 2 := by rw [one_div_pow]
    rw [e1, e2, e3]
    nlinarith
  have hq' : periodize l (heatKernel (t / 4)) 0 ≤ 6 / (Real.pi * t) + 3 / 2 * (1 / a ^ 2) := by
    have e : 1 / (4 * Real.pi * (t / 8)) = 2 / (Real.pi * t) := by field_simp; ring
    have e' : 1 / (Real.pi * (t / 8)) = 8 / (Real.pi * t) := by field_simp
    rw [e] at hq
    rw [e'] at hamgm
    change _ ≤ 2 / (Real.pi * t) + 1 / (a * r) + 1 / a ^ 2 at hq
    have h2 : 2 / (Real.pi * t) = 2 * (1 / (Real.pi * t)) := by ring
    have h6 : 6 / (Real.pi * t) = 6 * (1 / (Real.pi * t)) := by ring
    have h8 : 8 / (Real.pi * t) = 8 * (1 / (Real.pi * t)) := by ring
    rw [h2] at hq
    rw [h8] at hamgm
    rw [h6]
    linarith
  -- `e^{-u} ≤ 1` and `e^{-u} / a² ≤ 1/(u a²) = 2/(π² t)`
  have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexp2 : Real.exp (-u) * (1 / a ^ 2) ≤ 2 / (Real.pi ^ 2 * t) := by
    have h := mul_exp_neg_le (u := u) one_pos
    rw [one_mul, inv_one] at h
    have hue : u = Real.pi ^ 2 * t / (2 * a ^ 2) := by
      rw [hu, hκ]
      field_simp
      ring
    have hpos : 0 < Real.exp (-u) := Real.exp_pos _
    calc Real.exp (-u) * (1 / a ^ 2) = (u * Real.exp (-u)) * (2 / (Real.pi ^ 2 * t)) := by
          rw [hue]
          field_simp
      _ ≤ 1 * (2 / (Real.pi ^ 2 * t)) := by gcongr
      _ = _ := one_mul _
  have hq0 : 0 ≤ periodize l (heatKernel (t / 4)) 0 :=
    tsum_nonneg fun _ => (Foundations.HeightHeat.kernel_pos (by positivity) _).le
  have hfin : Real.exp (-u) * periodize l (heatKernel (t / 4)) 0 ≤ 3 / t := by
    have hstep : Real.exp (-u) * periodize l (heatKernel (t / 4)) 0 ≤
        6 / (Real.pi * t) + 3 / 2 * (2 / (Real.pi ^ 2 * t)) := by
      have hEu : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
      calc Real.exp (-u) * periodize l (heatKernel (t / 4)) 0
          ≤ Real.exp (-u) * (6 / (Real.pi * t) + 3 / 2 * (1 / a ^ 2)) := by gcongr
        _ = Real.exp (-u) * (6 / (Real.pi * t)) + 3 / 2 * (Real.exp (-u) * (1 / a ^ 2)) := by
            ring
        _ ≤ 1 * (6 / (Real.pi * t)) + 3 / 2 * (2 / (Real.pi ^ 2 * t)) := by
            gcongr
        _ = _ := by rw [one_mul]
    refine hstep.trans ?_
    have e1 : 6 / (Real.pi * t) ≤ 2 / t := by
      rw [div_le_div_iff₀ (by positivity) ht]
      nlinarith
    have e2 : 3 / 2 * (2 / (Real.pi ^ 2 * t)) ≤ 1 / t := by
      rw [show 3 / 2 * (2 / (Real.pi ^ 2 * t)) = 3 / (Real.pi ^ 2 * t) by ring,
        div_le_div_iff₀ (by positivity) ht]
      nlinarith
    have : 2 / t + 1 / t = 3 / t := by ring
    linarith
  calc curv l t ≤ 4 / t * (Real.exp (-u) * periodize l (heatKernel (t / 4)) 0) := by
        rw [← mul_assoc]; exact hF
    _ ≤ 4 / t * (3 / t) := by gcongr
    _ = 12 / t ^ 2 := by ring

end KPZ.Weak.TwoPoints.LimitAux
