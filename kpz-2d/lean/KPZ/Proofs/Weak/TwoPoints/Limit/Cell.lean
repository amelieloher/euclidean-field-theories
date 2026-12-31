module

public import KPZ.Proofs.Weak.TwoPoints.Limit.Pointwise
public import KPZ.Statements.Weak.TwoPointsSteps
import KPZ.Proofs.Weak.TwoPoints.Limit.FourierBounds
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Paper 1, Remark 6.7: the periodised heat kernel on the fundamental cell

* `p^l_1(y) ≤ 24 e^{-|y|²/4}` on the cell `(-l/2, l/2)²` for `l ≥ 1` (a point of the cell is
  closer to the origin than to any other lattice point, coordinatewise);
* `1_{cell l}(y) p^l_1(y) → p_1(y)` as `l → ∞`;
* `p^l_t` is even and has mass one on every translate of the cell;
* joint measurability of the smoothed kernel `K_{d,l}` and of `a_{d,l}`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Weak.TwoPoints.LimitAux

/-- Coordinatewise: a point of the cell is far from a nonzero lattice coordinate. -/
private theorem coord_sq_le {a u v : ℝ} (hu : 2 * |u| < a) (hv : v = 0 ∨ a ≤ |v|) :
    u ^ 2 / 2 + v ^ 2 / 8 ≤ (u - v) ^ 2 := by
  rcases hv with rfl | hv
  · nlinarith [sq_nonneg u]
  · have hA := abs_nonneg u
    have h1 := abs_sub_abs_le_abs_sub v u
    rw [abs_sub_comm] at h1
    have hBA : 0 ≤ |v| - |u| := by linarith
    have h2 : (|v| - |u|) ^ 2 ≤ (u - v) ^ 2 := by
      rw [← sq_abs (u - v)]
      exact pow_le_pow_left₀ hBA h1 2
    have h3 : 0 ≤ (|v| - 2 * |u|) * (7 / 8 * |v| - |u| / 4) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_abs u, sq_abs v]

/-- For `y` in the cell and `β ∈ lℤ²`: `|y - β|² ≥ |y|²/2 + |β|²/8`. -/
theorem norm_sub_lattice_sq_ge {l : ℝ≥0∞} (hlt : l < ⊤) {y : Plane} (hy : y ∈ cell l)
    {β : Plane} (hβ : β ∈ lattice l) :
    ‖y‖ ^ 2 / 2 + ‖β‖ ^ 2 / 8 ≤ ‖y - β‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := hβ
  set a := l.toReal
  have hc (i : Fin 2) : 2 * |y i| < a :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hlt.ne).1 (hy i)
  have hv (i : Fin 2) : (a • (WithLp.toLp 2 (fun i => (m i : ℝ)) : Plane)) i = 0 ∨
      a ≤ |(a • (WithLp.toLp 2 (fun i => (m i : ℝ)) : Plane)) i| := by
    change a * (m i : ℝ) = 0 ∨ a ≤ |a * (m i : ℝ)|
    by_cases hm : m i = 0
    · left
      simp [hm]
    · right
      have ha : 0 ≤ a := ENNReal.toReal_nonneg
      rw [abs_mul, abs_of_nonneg ha]
      have : (1 : ℝ) ≤ |(m i : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hm
      nlinarith
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply]
  have h0 := coord_sq_le (hc 0) (hv 0)
  have h1 := coord_sq_le (hc 1) (hv 1)
  linarith

/-- **`p^l_1(y) ≤ 24 e^{-|y|²/4}` on the cell**, for `1 ≤ l < ∞`. -/
theorem periodize_heat_one_le_cell {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {y : Plane}
    (hy : y ∈ cell l) :
    periodize l (heatKernel 1) y ≤ 24 * Real.exp (-‖y‖ ^ 2 / 4) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have ha := (ENNReal.toReal_pos hl0.ne' hlt.ne).ne'
  have hs1 := freeHeat_summable ha one_pos y
  have hs8 := freeHeat_summable ha (by norm_num : (0 : ℝ) < 8) 0
  have hterm : ∀ β : lattice l, heatKernel 1 (y - β) ≤
      8 * Real.exp (-‖y‖ ^ 2 / 4) * heatKernel 8 (0 - β) := by
    intro β
    have hn := norm_sub_lattice_sq_ge hlt hy β.2
    simp only [heatKernel, zero_sub, norm_neg]
    have hexp : Real.exp (-‖y - (β : Plane)‖ ^ 2 / (2 * 1)) ≤
        Real.exp (-‖y‖ ^ 2 / 4) * Real.exp (-‖(β : Plane)‖ ^ 2 / (2 * 8)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    have hc : (2 * Real.pi * 1)⁻¹ = 8 * (2 * Real.pi * 8)⁻¹ := by field_simp
    rw [hc]
    calc 8 * (2 * Real.pi * 8)⁻¹ * Real.exp (-‖y - (β : Plane)‖ ^ 2 / (2 * 1))
        ≤ 8 * (2 * Real.pi * 8)⁻¹ *
          (Real.exp (-‖y‖ ^ 2 / 4) * Real.exp (-‖(β : Plane)‖ ^ 2 / (2 * 8))) := by gcongr
      _ = _ := by ring
  have hle := hs1.tsum_le_tsum hterm (hs8.mul_left _)
  rw [tsum_mul_left] at hle
  have h3 := periodize_heat_le_three hl (by norm_num : (1 : ℝ) ≤ 8) 0
  unfold periodize at h3 ⊢
  refine hle.trans ?_
  have he : 0 ≤ 8 * Real.exp (-‖y‖ ^ 2 / 4) := by positivity
  calc 8 * Real.exp (-‖y‖ ^ 2 / 4) * ∑' β : lattice l, heatKernel 8 (0 - β)
      ≤ 8 * Real.exp (-‖y‖ ^ 2 / 4) * 3 := by gcongr
    _ = _ := by ring

/-- The dominating function `216 e^{-|y|²/8} ≥ p^l_1(y) (1 + |y|²)` on the cell. -/
theorem periodize_heat_one_mul_le_cell {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {y : Plane}
    (hy : y ∈ cell l) :
    periodize l (heatKernel 1) y * (1 + ‖y‖ ^ 2) ≤ 216 * Real.exp (-(1 / 8) * ‖y‖ ^ 2) := by
  have h := periodize_heat_one_le_cell hl hlt hy
  have hu := mul_exp_neg_le (s := 1 / 8) (u := ‖y‖ ^ 2) (by norm_num)
  have he : Real.exp (-‖y‖ ^ 2 / 4) = Real.exp (-(1 / 8) * ‖y‖ ^ 2) *
      Real.exp (-(1 / 8 * ‖y‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE1 : Real.exp (-(1 / 8 * ‖y‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := sq_nonneg ‖y‖
    linarith)
  have hE : 0 ≤ Real.exp (-(1 / 8) * ‖y‖ ^ 2) := (Real.exp_pos _).le
  have hq0 : 0 ≤ periodize l (heatKernel 1) y := periodize_heat_nonneg l zero_le_one y
  calc periodize l (heatKernel 1) y * (1 + ‖y‖ ^ 2)
      ≤ 24 * Real.exp (-‖y‖ ^ 2 / 4) * (1 + ‖y‖ ^ 2) := by gcongr
    _ = 24 * Real.exp (-(1 / 8) * ‖y‖ ^ 2) * (Real.exp (-(1 / 8 * ‖y‖ ^ 2)) +
        ‖y‖ ^ 2 * Real.exp (-(1 / 8 * ‖y‖ ^ 2))) := by rw [he]; ring
    _ ≤ 24 * Real.exp (-(1 / 8) * ‖y‖ ^ 2) * (1 + (1 / 8)⁻¹) := by gcongr
    _ = _ := by norm_num; ring

/-- A point lies in the cell of every large side. -/
theorem eventually_mem_cell (y : Plane) :
    ∀ᶠ a : ℝ in atTop, y ∈ cell (ENNReal.ofReal a) := by
  filter_upwards [eventually_gt_atTop (2 * ‖y‖)] with a ha i
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [norm_nonneg y])]
  have := PiLp.norm_apply_le y i
  rw [Real.norm_eq_abs] at this
  linarith

/-- `1_{cell l}(y) p^l_1(y) → p_1(y)` as `l → ∞`. -/
theorem tendsto_indicator_periodize_heat (y : Plane) :
    Tendsto (fun a : ℝ => (cell (ENNReal.ofReal a)).indicator
      (periodize (ENNReal.ofReal a) (heatKernel 1)) y) atTop (𝓝 (heatKernel 1 y)) := by
  have herr := tendsto_heat_error 1
  have hup : Tendsto (fun a : ℝ => heatKernel 1 y +
      4 * (1 / (a * Real.sqrt (Real.pi * (2 * 1))) + 1 / a ^ 2)) atTop (𝓝 (heatKernel 1 y)) := by
    simpa only [add_zero] using tendsto_const_nhds.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_mem_cell y, eventually_ge_atTop (2 * ‖y‖ + 1)] with a hy ha
    rw [indicator_of_mem hy]
    have hl : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.2 (by linarith [norm_nonneg y])
    have h := periodize_heat_sub_le hl ENNReal.ofReal_lt_top one_pos (x := y) (by
      rw [ENNReal.toReal_ofReal (by linarith [norm_nonneg y])]; linarith)
    linarith [h.1]
  · filter_upwards [eventually_mem_cell y, eventually_ge_atTop (2 * ‖y‖ + 1)] with a hy ha
    rw [indicator_of_mem hy]
    have ha0 : 0 ≤ a := by linarith [norm_nonneg y]
    have hl : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.2 (by linarith [norm_nonneg y])
    have h := periodize_heat_sub_le hl ENNReal.ofReal_lt_top one_pos (x := y) (by
      rw [ENNReal.toReal_ofReal ha0]; linarith)
    rw [ENNReal.toReal_ofReal ha0] at h
    linarith [h.2]

/-- The periodised heat kernel is even. -/
theorem periodize_heat_neg (l : ℝ≥0∞) (t : ℝ) (x : Plane) :
    periodize l (heatKernel t) (-x) = periodize l (heatKernel t) x := by
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg β.1)
      right_inv := fun β => Subtype.ext (neg_neg β.1) }
  unfold periodize
  rw [← e.tsum_eq]
  congr 1
  funext β
  change heatKernel t (-x - -(β : Plane)) = heatKernel t (x - β)
  rw [show -x - -(β : Plane) = -(x - β) by abel]
  simp only [heatKernel, norm_neg]

/-- Mass one of `p^l_t(c - ·)` on the cell. -/
theorem lintegral_cell_periodize_heat {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t)
    (c : Plane) :
    ∫⁻ z in cell l, ENNReal.ofReal (periodize l (heatKernel t) (c - z)) = 1 := by
  have he (z : Plane) : periodize l (heatKernel t) (c - z) = periodize l (heatKernel t) (z - c) := by
    rw [← periodize_heat_neg, neg_sub]
  simp_rw [he]
  exact Contraction.periodicHeat_mass hl hlt ht c

/-! ### Measurability -/

theorem measurable_torusBracket (l : ℝ≥0∞) :
    Measurable (fun q : ((Plane × Plane) × ℝ) × Plane =>
      torusBracket l q.1.2 q.1.1.1 q.1.1.2 q.2) := by
  have hm := Foundations.Killing.measurable_periodized_heat l
  have h1 : Measurable (fun q : ((Plane × Plane) × ℝ) × Plane =>
      periodize l (heatKernel (2 * (q.1.2 - 1))) (q.1.1.1 - q.1.1.2 - q.2)) :=
    hm.comp ((measurable_const.mul (measurable_fst.snd.sub measurable_const)).prodMk
      ((measurable_fst.fst.fst.sub measurable_fst.fst.snd).sub measurable_snd))
  have h2 : Measurable (fun q : ((Plane × Plane) × ℝ) × Plane =>
      periodize l (heatKernel (2 * q.1.2 - 1)) (q.1.1.1 - q.2)) :=
    hm.comp (((measurable_const.mul measurable_fst.snd).sub measurable_const).prodMk
      (measurable_fst.fst.fst.sub measurable_snd))
  have h3 : Measurable (fun q : ((Plane × Plane) × ℝ) × Plane =>
      periodize l (heatKernel (2 * q.1.2 - 1)) (q.1.1.2 - q.2)) :=
    hm.comp (((measurable_const.mul measurable_fst.snd).sub measurable_const).prodMk
      (measurable_fst.fst.snd.sub measurable_snd))
  have h4 : Measurable (fun q : ((Plane × Plane) × ℝ) × Plane =>
      periodize l (heatKernel (2 * q.1.2)) (-q.2)) :=
    hm.comp ((measurable_const.mul measurable_fst.snd).prodMk measurable_snd.neg)
  unfold torusBracket
  exact ((h1.sub (measurable_const.mul h2)).sub (measurable_const.mul h3)).add
    (measurable_const.mul h4)

variable (η : Mollifier)

theorem stronglyMeasurable_torusK (d : ℝ) (l : ℝ≥0∞) :
    StronglyMeasurable (fun q : (Plane × Plane) × ℝ => torusK η d l q.2 q.1.1 q.1.2) := by
  have hρ : Measurable (fun q : ((Plane × Plane) × ℝ) × Plane => rescale d η.autocorr q.2) :=
    (resolvent_continuous_rescale_autocorr η d).measurable.comp measurable_snd
  exact (hρ.mul (measurable_torusBracket l)).stronglyMeasurable.integral_prod_right'

theorem twoPointsTorusKernel_eq (d : ℝ) (l : ℝ≥0∞) (y z : Plane) :
    twoPointsTorusKernel η d l y z = ∫ σ in Ioi (1 : ℝ), torusK η d l σ y z := rfl

theorem stronglyMeasurable_twoPointsTorusKernel (d : ℝ) (l : ℝ≥0∞) :
    StronglyMeasurable (fun p : Plane × Plane => twoPointsTorusKernel η d l p.1 p.2) :=
  (stronglyMeasurable_torusK η d l).integral_prod_right'

end KPZ.Weak.TwoPoints.LimitAux
