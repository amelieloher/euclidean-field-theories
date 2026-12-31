module

public import KPZ.Defs.Plane
import KPZ.Proofs.Weak.TwoPoints.Limit.FourierBounds
import KPZ.Proofs.Weak.SmallTorus.HeatBounds
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Paper 1, Remark 6.7: the bracket of `(e.ex.a)` on the torus

The integrand of `a_{d,l}` (`KPZ.Weak.twoPointsTorusKernel`) is `ρ_d(w)` times the bracket
`p^l_{2(σ-1)}(y-z-w) - 2 p^l_{2σ-1}(y-w) - 2 p^l_{2σ-1}(z-w) + 3 p^l_{2σ}(-w)`.

* Far from `σ = 1`: for `σ ≥ 1 + δ` (`0 < δ ≤ 1`) and `|w| ≤ 1/4`, the bracket is at most
  `42 (1 + |y|²)(1 + |z|²) / (δ² σ²)`, uniformly in `l`: by the Fourier bounds
  (`FourierBounds.lean`) each kernel is its value at the origin up to `|x|²/2 · F_l(τ)`, the
  values at the origin at the three times `τ, τ+1, τ+2` (`τ = 2(σ-1)`) differ by `F_l(τ)/2`
  per unit of time, the four constants cancel (`1 - 2 - 2 + 3 = 0`), and `F_l(τ) ≤ 12/τ²`.
* Near `σ = 1`: the bracket is at most `p^l_{2(σ-1)}(y-z-w) + 21` for `l ≥ 1`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.LimitAux

/-- The bracket of `(e.ex.a)` on the torus `𝕋_l`, at the smoothing variable `w`. -/
noncomputable def torusBracket (l : ℝ≥0∞) (σ : ℝ) (y z w : Plane) : ℝ :=
  periodize l (heatKernel (2 * (σ - 1))) (y - z - w) -
    2 * periodize l (heatKernel (2 * σ - 1)) (y - w) -
    2 * periodize l (heatKernel (2 * σ - 1)) (z - w) +
    3 * periodize l (heatKernel (2 * σ)) (-w)

/-- The weight `(1 + |y|²)(1 + |z|²)`. -/
noncomputable def weight (y z : Plane) : ℝ := (1 + ‖y‖ ^ 2) * (1 + ‖z‖ ^ 2)

theorem weight_pos (y z : Plane) : 0 < weight y z := by
  unfold weight
  positivity

private theorem norm_sq_bound {y z w : Plane} (hw : ‖w‖ ≤ 1 / 4) :
    ‖y - z - w‖ ^ 2 + 2 * ‖y - w‖ ^ 2 + 2 * ‖z - w‖ ^ 2 + 3 * ‖-w‖ ^ 2 + 4 ≤
      7 * weight y z := by
  have h1 : ‖y - z - w‖ ≤ ‖y‖ + ‖z‖ + ‖w‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have h2 : ‖y - w‖ ≤ ‖y‖ + ‖w‖ := norm_sub_le _ _
  have h3 : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
  rw [norm_neg]
  set Y := ‖y‖
  set Z := ‖z‖
  set W := ‖w‖
  have hY : 0 ≤ Y := norm_nonneg y
  have hZ : 0 ≤ Z := norm_nonneg z
  have hW : 0 ≤ W := norm_nonneg w
  have e1 : ‖y - z - w‖ ^ 2 ≤ 3 * Y ^ 2 + 3 * Z ^ 2 + 3 * W ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (Y - Z), sq_nonneg (Y - W), sq_nonneg (Z - W)]
  have e2 : ‖y - w‖ ^ 2 ≤ 2 * Y ^ 2 + 2 * W ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (Y - W)]
  have e3 : ‖z - w‖ ^ 2 ≤ 2 * Z ^ 2 + 2 * W ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (Z - W)]
  have e4 : W ^ 2 ≤ 1 / 16 := by nlinarith
  have e5 : 0 ≤ Y ^ 2 * Z ^ 2 := by positivity
  have hw7 : 7 * weight y z = 7 + 7 * Y ^ 2 + 7 * Z ^ 2 + 7 * (Y ^ 2 * Z ^ 2) := by
    unfold weight
    ring
  rw [hw7]
  linarith

/-- **The bracket far from `σ = 1`**, uniformly in the side `l`. -/
theorem abs_torusBracket_le_far {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {δ σ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hσ : 1 + δ ≤ σ) (y z : Plane) {w : Plane} (hw : ‖w‖ ≤ 1 / 4) :
    |torusBracket l σ y z w| ≤ 42 / (δ ^ 2 * σ ^ 2) * weight y z := by
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  set τ := 2 * (σ - 1) with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have e1 : 2 * σ - 1 = τ + 1 := by rw [hτ]; ring
  have e2 : 2 * σ = τ + 1 + 1 := by rw [hτ]; ring
  set q := fun (s : ℝ) (x : Plane) => periodize l (heatKernel s) x with hq
  have hF := curv_le hl hlt hτ0
  have hF0 : 0 ≤ curv l τ := tsum_nonneg fun m => curvTerm_nonneg l τ m
  have hF1 : curv l (τ + 1) ≤ curv l τ := curv_antitone ha hτ0 zero_le_one
  have hF2 : curv l (τ + 1 + 1) ≤ curv l τ :=
    (curv_antitone ha (by positivity) zero_le_one).trans hF1
  have b1 := abs_periodize_heat_sub_le hl hlt hτ0 (y - z - w)
  have b2 := abs_periodize_heat_sub_le hl hlt (by positivity : 0 < τ + 1) (y - w)
  have b3 := abs_periodize_heat_sub_le hl hlt (by positivity : 0 < τ + 1) (z - w)
  have b4 := abs_periodize_heat_sub_le hl hlt (by positivity : 0 < τ + 1 + 1) (-w)
  have c1 := periodize_heat_zero_sub_le hl hlt hτ0 zero_le_one
  have c2 := periodize_heat_zero_sub_le hl hlt (by positivity : 0 < τ + 1) zero_le_one
  have hn := norm_sq_bound (y := y) (z := z) hw
  have hsq := fun x : Plane => sq_nonneg ‖x‖
  have hkey : |torusBracket l σ y z w| ≤ 7 / 2 * curv l τ * weight y z := by
    unfold torusBracket
    rw [e1, e2]
    rw [abs_le] at b1 b2 b3 b4 ⊢
    have m1 : ‖y - w‖ ^ 2 / 2 * curv l (τ + 1) ≤ ‖y - w‖ ^ 2 / 2 * curv l τ :=
      mul_le_mul_of_nonneg_left hF1 (by positivity)
    have m2 : ‖z - w‖ ^ 2 / 2 * curv l (τ + 1) ≤ ‖z - w‖ ^ 2 / 2 * curv l τ :=
      mul_le_mul_of_nonneg_left hF1 (by positivity)
    have m3 : ‖-w‖ ^ 2 / 2 * curv l (τ + 1 + 1) ≤ ‖-w‖ ^ 2 / 2 * curv l τ :=
      mul_le_mul_of_nonneg_left hF2 (by positivity)
    have m4 : 1 / 2 * curv l (τ + 1) ≤ 1 / 2 * curv l τ :=
      mul_le_mul_of_nonneg_left hF1 (by norm_num)
    have hW : (‖y - z - w‖ ^ 2 + 2 * ‖y - w‖ ^ 2 + 2 * ‖z - w‖ ^ 2 + 3 * ‖-w‖ ^ 2 + 4) *
        curv l τ ≤ 7 * weight y z * curv l τ := mul_le_mul_of_nonneg_right hn hF0
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, c1.1, c1.2,
      c2.1, c2.2]
  refine hkey.trans ?_
  have hW := weight_pos y z
  have hτσ : δ * σ ≤ τ := by
    rw [hτ]
    nlinarith [mul_le_mul_of_nonneg_right hσ (by linarith : (0 : ℝ) ≤ 2 - δ),
      mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 1 - δ)]
  have hδσ : 0 < δ * σ := by nlinarith
  calc 7 / 2 * curv l τ * weight y z ≤ 7 / 2 * (12 / τ ^ 2) * weight y z := by gcongr
    _ ≤ 7 / 2 * (12 / (δ * σ) ^ 2) * weight y z := by gcongr
    _ = 42 / (δ ^ 2 * σ ^ 2) * weight y z := by
        rw [mul_pow]
        ring

/-- `p^l_t ≤ 3` for `t ≥ 1` and `l ≥ 1`. -/
theorem periodize_heat_le_three {l : ℝ≥0∞} (hl : 1 ≤ l) {t : ℝ} (ht : 1 ≤ t) (x : Plane) :
    periodize l (heatKernel t) x ≤ 3 := by
  have hs : 0 < t / 2 := by linarith
  have h := (SmallTorus.resolvent_shifted_heat_bounds hl hs x).2
  rw [show 2 * (t / 2) = t by ring] at h
  refine h.trans ?_
  have hπ := Real.pi_gt_three
  have h1 : 1 / (4 * Real.pi * (t / 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h2 : 1 / Real.sqrt (Real.pi * (t / 2)) ≤ 1 := by
    rw [div_le_one (by positivity), Real.one_le_sqrt]
    nlinarith
  linarith

theorem periodize_heat_nonneg (l : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (x : Plane) :
    0 ≤ periodize l (heatKernel t) x :=
  tsum_nonneg fun _ => resolvent_heatKernel_nonneg ht _

/-- **The bracket near `σ = 1`**: `|bracket| ≤ p^l_{2(σ-1)}(y-z-w) + 21` for `l ≥ 1`. -/
theorem abs_torusBracket_le_near {l : ℝ≥0∞} (hl : 1 ≤ l) {σ : ℝ} (hσ : 1 ≤ σ) (y z w : Plane) :
    |torusBracket l σ y z w| ≤ periodize l (heatKernel (2 * (σ - 1))) (y - z - w) + 21 := by
  have h0 := periodize_heat_nonneg l (by linarith : 0 ≤ 2 * (σ - 1)) (y - z - w)
  have h1 := periodize_heat_nonneg l (by linarith : 0 ≤ 2 * σ - 1) (y - w)
  have h2 := periodize_heat_nonneg l (by linarith : 0 ≤ 2 * σ - 1) (z - w)
  have h3 := periodize_heat_nonneg l (by linarith : 0 ≤ 2 * σ) (-w)
  have g1 := periodize_heat_le_three hl (by linarith : 1 ≤ 2 * σ - 1) (y - w)
  have g2 := periodize_heat_le_three hl (by linarith : 1 ≤ 2 * σ - 1) (z - w)
  have g3 := periodize_heat_le_three hl (by linarith : 1 ≤ 2 * σ) (-w)
  unfold torusBracket
  rw [abs_le]
  constructor <;> linarith

end KPZ.Weak.TwoPoints.LimitAux
