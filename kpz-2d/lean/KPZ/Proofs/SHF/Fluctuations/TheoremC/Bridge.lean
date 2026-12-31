module

public import KPZ.Defs.SHF.Kernels
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Theorem C(d) of the SHF paper: the bridge between the two smoothing times

Source: `paper-shf/sections/06-fluctuations.tex:44-48` ((e.fixed)) and `:53-60`.

* `flowKernel_compose`: (e.fixed) at the level of kernels, at every sample point: with
  `s = B - 1`, `K^{Z,B}_{0,T}(0,0) = ∬ p_s(x) p_s(y) K^{Z,1}_{s,T-s}(x,y) dx dy` (Chapman–Kolmogorov
  `∫ p_s(x) p_1(x'-x) dx = p_{s+1}(x')`).
* `lintegral_bridge_upper`, `lintegral_bridge_lower`: for the weight
  `p_s(x) p_{T'}(y-x) p_s(y)` and `s ≤ B`,
  `(16/25) p_{2s+T'}(0) ≤ ∬ p_s(x) p_{T'}(y-x) p_s(y) e^{±(|x|²+|y|²)/(8B)} dx dy ≤ (16/9) p_{2s+T'}(0)`,
  from `p_s(x) e^{c|x|²/(8s)} = (4/(4-c)) p_{4s/(4-c)}(x)` (the device of
  `KPZ.SHF.MollifiedEnds`, Theorem 6.3) and Chapman–Kolmogorov. The paper uses
  `ω ≤ (T/T') p_s(x)p_s(y)` and `∫ p_s e^{|x|²/(8bT)} ≤ 4/3` for the upper bound and a Gaussian
  bound on the event `{|x|, |y| ≤ √T}` for the lower bound; the weights `e^{±…}` do both.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

theorem hk_pos {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heatKernel t x :=
  Foundations.HeightHeat.kernel_pos ht x

theorem hk_neg (t : ℝ) (x : Plane) : heatKernel t (-x) = heatKernel t x := by
  simp only [heatKernel, norm_neg]

theorem hk_zero (t : ℝ) : heatKernel t (0 : Plane) = (2 * Real.pi * t)⁻¹ := by
  simp [heatKernel]

theorem hk_le_zero {t : ℝ} (ht : 0 < t) (x : Plane) : heatKernel t x ≤ heatKernel t 0 := by
  rw [hk_zero]
  unfold heatKernel
  have : Real.exp (-‖x‖ ^ 2 / (2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x‖])
      (by positivity))
  have : 0 ≤ (2 * Real.pi * t)⁻¹ := by positivity
  nlinarith

theorem continuous_hk (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  fun_prop

/-- **(e.fixed) for kernels**, at every sample point. -/
theorem flowKernel_compose {Ω : Type*} [MeasurableSpace Ω] {Z : Flow Ω} (hZ : IsRandomFlow Z)
    {B T : ℝ} (hB : 1 < B) (hT : 2 * B < T) (ω : Ω) :
    flowKernel Z B 0 T 0 0 ω = ∫⁻ z : Plane × Plane,
      ENNReal.ofReal (heatKernel (B - 1) z.1 * heatKernel (B - 1) z.2) *
        flowKernel Z 1 (B - 1) (T - (B - 1)) z.1 z.2 ω := by
  have hs : 0 < B - 1 := by linarith
  set μ := Z B (T - B) ω
  have : IsLocallyFiniteMeasure μ := hZ.locallyFinite B (T - B) (by linarith) ω
  have hK : ∀ z : Plane × Plane, flowKernel Z 1 (B - 1) (T - (B - 1)) z.1 z.2 ω =
      ∫⁻ w, ENNReal.ofReal (heatKernel 1 (w.1 - z.1) * heatKernel 1 (z.2 - w.2)) ∂μ := by
    intro z
    rw [flowKernel, ite_eq_left_iff.2 fun h => absurd (by linarith) h]
    have h1 : B - 1 + 1 = B := by ring
    have h2 : T - (B - 1) - 1 = T - B := by ring
    rw [h1, h2]
  rw [flowKernel, ite_eq_left_iff.2 fun h => absurd (by linarith) h, zero_add]
  simp_rw [hK]
  have hmeas : Measurable fun p : (Plane × Plane) × (Plane × Plane) =>
      ENNReal.ofReal (heatKernel (B - 1) p.1.1 * heatKernel (B - 1) p.1.2) *
        ENNReal.ofReal (heatKernel 1 (p.2.1 - p.1.1) * heatKernel 1 (p.1.2 - p.2.2)) := by
    have c1 : Continuous fun p : (Plane × Plane) × (Plane × Plane) =>
        heatKernel (B - 1) p.1.1 * heatKernel (B - 1) p.1.2 :=
      ((continuous_hk _).comp (continuous_fst.comp continuous_fst)).mul
        ((continuous_hk _).comp (continuous_snd.comp continuous_fst))
    have c2 : Continuous fun p : (Plane × Plane) × (Plane × Plane) =>
        heatKernel 1 (p.2.1 - p.1.1) * heatKernel 1 (p.1.2 - p.2.2) :=
      ((continuous_hk _).comp ((continuous_fst.comp continuous_snd).sub
        (continuous_fst.comp continuous_fst))).mul
        ((continuous_hk _).comp ((continuous_snd.comp continuous_fst).sub
          (continuous_snd.comp continuous_snd)))
    exact (ENNReal.measurable_ofReal.comp c1.measurable).mul
      (ENNReal.measurable_ofReal.comp c2.measurable)
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun w => ?_
  have hpt : ∀ z : Plane × Plane,
      ENNReal.ofReal (heatKernel (B - 1) z.1 * heatKernel (B - 1) z.2) *
        ENNReal.ofReal (heatKernel 1 (w.1 - z.1) * heatKernel 1 (z.2 - w.2)) =
      ENNReal.ofReal (heatKernel (B - 1) (z.1 - 0) * heatKernel 1 (w.1 - z.1)) *
        ENNReal.ofReal (heatKernel 1 (z.2 - w.2) * heatKernel (B - 1) (0 - z.2)) := by
    intro z
    rw [sub_zero, zero_sub, hk_neg,
      ← ENNReal.ofReal_mul (mul_pos (hk_pos hs z.1) (hk_pos hs z.2)).le,
      ← ENNReal.ofReal_mul (mul_pos (hk_pos hs z.1) (hk_pos one_pos (w.1 - z.1))).le]
    congr 1
    ring
  simp_rw [hpt]
  rw [Measure.volume_eq_prod,
    lintegral_prod_mul
      (f := fun x : Plane => ENNReal.ofReal (heatKernel (B - 1) (x - 0) * heatKernel 1 (w.1 - x)))
      (g := fun y : Plane => ENNReal.ofReal (heatKernel 1 (y - w.2) * heatKernel (B - 1) (0 - y)))
      (ENNReal.measurable_ofReal.comp (((continuous_hk _).comp (continuous_id.sub
        continuous_const)).mul ((continuous_hk _).comp (continuous_const.sub
          continuous_id))).measurable).aemeasurable
      (ENNReal.measurable_ofReal.comp (((continuous_hk _).comp (continuous_id.sub
        continuous_const)).mul ((continuous_hk _).comp (continuous_const.sub
          continuous_id))).measurable).aemeasurable,
    lintegral_heatKernel_mul hs one_pos 0 w.1, lintegral_heatKernel_mul one_pos hs w.2 0,
    ← ENNReal.ofReal_mul (hk_pos (by linarith) _).le, sub_zero,
    show B - 1 + 1 = B by ring, show 1 + (B - 1) = B by ring]

/-- `p_S(y) e^{c|y|²/(8S)} = k p_{S'}(y)`. -/
theorem heatKernel_mul_exp {S : ℝ} (hS : 0 < S) (c : ℝ) (hc : c < 4) (y : Plane) :
    heatKernel S y * Real.exp (c * ‖y‖ ^ 2 / (8 * S)) =
      4 / (4 - c) * heatKernel (4 * S / (4 - c)) y := by
  have h4 : 0 < 4 - c := by linarith
  unfold heatKernel
  rw [mul_assoc, ← Real.exp_add, ← mul_assoc]
  congr 1
  · field_simp
  · congr 1
    field_simp
    ring

/-- The weight with a Gaussian factor, exactly. -/
theorem lintegral_bridge_exp {s T' B κ : ℝ} (hs : 0 < s) (hT' : 0 < T') (hB : 0 < B)
    (hc : κ * s / B < 4) :
    ∫⁻ z : Plane × Plane, ENNReal.ofReal (heatKernel s z.1 * heatKernel s z.2) *
        ENNReal.ofReal (heatKernel T' (z.2 - z.1) *
          Real.exp (κ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (8 * B))) =
      ENNReal.ofReal ((4 / (4 - κ * s / B)) ^ 2 *
        heatKernel (4 * s / (4 - κ * s / B) + T' + 4 * s / (4 - κ * s / B)) 0) := by
  set c := κ * s / B
  have h4 : 0 < 4 - c := by linarith
  set S' := 4 * s / (4 - c)
  have hS' : 0 < S' := by positivity
  have hk : 0 < 4 / (4 - c) := by positivity
  have hexp : ∀ x : Plane, Real.exp (κ * ‖x‖ ^ 2 / (8 * B)) = Real.exp (c * ‖x‖ ^ 2 / (8 * s)) := by
    intro x
    congr 1
    simp only [c]
    field_simp
  have hpt : ∀ z : Plane × Plane,
      ENNReal.ofReal (heatKernel s z.1 * heatKernel s z.2) *
        ENNReal.ofReal (heatKernel T' (z.2 - z.1) *
          Real.exp (κ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (8 * B))) =
      ENNReal.ofReal ((4 / (4 - c)) ^ 2) *
        (ENNReal.ofReal (heatKernel S' (z.1 - 0) * heatKernel S' (0 - z.2)) *
          ENNReal.ofReal (heatKernel T' (z.2 - z.1))) := by
    intro z
    have e1 := heatKernel_mul_exp hs c (by linarith) z.1
    have e2 := heatKernel_mul_exp hs c (by linarith) z.2
    rw [← hexp] at e1 e2
    have p1 := hk_pos hs z.1
    have p2 := hk_pos hs z.2
    have p3 := hk_pos hS' z.1
    have p4 := hk_pos hS' z.2
    have p5 := hk_pos hT' (z.2 - z.1)
    rw [sub_zero, zero_sub, hk_neg, ← ENNReal.ofReal_mul (mul_pos p1 p2).le,
      ← ENNReal.ofReal_mul (mul_pos p3 p4).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_add, add_div, Real.exp_add]
    calc heatKernel s z.1 * heatKernel s z.2 *
          (heatKernel T' (z.2 - z.1) * (Real.exp (κ * ‖z.1‖ ^ 2 / (8 * B)) *
            Real.exp (κ * ‖z.2‖ ^ 2 / (8 * B))))
        = (heatKernel s z.1 * Real.exp (κ * ‖z.1‖ ^ 2 / (8 * B))) *
            (heatKernel s z.2 * Real.exp (κ * ‖z.2‖ ^ 2 / (8 * B))) *
            heatKernel T' (z.2 - z.1) := by ring
      _ = _ := by rw [e1, e2]; ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel_three hS' hS' hT',
    ← ENNReal.ofReal_mul (by positivity), sub_zero, add_comm S' T']

/-- **The upper weight.** -/
theorem lintegral_bridge_upper {s T' B : ℝ} (hs : 0 < s) (hT' : 0 < T') (hB : s ≤ B) :
    ∫⁻ z : Plane × Plane, ENNReal.ofReal (heatKernel s z.1 * heatKernel s z.2) *
        ENNReal.ofReal (heatKernel T' (z.2 - z.1) *
          Real.exp (1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (8 * B))) ≤
      ENNReal.ofReal (16 / 9 * heatKernel (2 * s + T') 0) := by
  have hB0 : 0 < B := lt_of_lt_of_le hs hB
  have hc1 : 1 * s / B ≤ 1 := by rw [one_mul, div_le_one hB0]; exact hB
  have hc0 : 0 < 1 * s / B := by positivity
  rw [lintegral_bridge_exp hs hT' hB0 (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  set c := 1 * s / B
  have h4 : 0 < 4 - c := by linarith
  have hk : 4 / (4 - c) ≤ 4 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith)
  have hk0 : 0 < 4 / (4 - c) := by positivity
  have hS : s ≤ 4 * s / (4 - c) := by rw [le_div_iff₀ h4]; nlinarith
  rw [hk_zero, hk_zero]
  have hπ := Real.pi_pos
  have h1 : (2 * Real.pi * (4 * s / (4 - c) + T' + 4 * s / (4 - c)))⁻¹ ≤
      (2 * Real.pi * (2 * s + T'))⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith)
  have h2 : (4 / (4 - c)) ^ 2 ≤ 16 / 9 := by nlinarith
  exact mul_le_mul h2 h1 (by positivity) (by norm_num)

/-- **The lower weight.** -/
theorem lintegral_bridge_lower {s T' B : ℝ} (hs : 0 < s) (hT' : 0 < T') (hB : s ≤ B) :
    ENNReal.ofReal (16 / 25 * heatKernel (2 * s + T') 0) ≤
      ∫⁻ z : Plane × Plane, ENNReal.ofReal (heatKernel s z.1 * heatKernel s z.2) *
        ENNReal.ofReal (heatKernel T' (z.2 - z.1) *
          Real.exp (-1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (8 * B))) := by
  have hB0 : 0 < B := lt_of_lt_of_le hs hB
  have hc1 : -1 * s / B ≥ -1 := by
    rw [ge_iff_le, le_div_iff₀ hB0]; linarith
  have hc0 : -1 * s / B < 0 := div_neg_of_neg_of_pos (by linarith) hB0
  rw [lintegral_bridge_exp hs hT' hB0 (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  set c := -1 * s / B
  have h4 : 0 < 4 - c := by linarith
  have hk : 4 / 5 ≤ 4 / (4 - c) := div_le_div_of_nonneg_left (by norm_num) h4 (by linarith)
  have hS : 4 * s / (4 - c) ≤ s := by rw [div_le_iff₀ h4]; nlinarith
  have hS0 : 0 < 4 * s / (4 - c) := by positivity
  rw [hk_zero, hk_zero]
  have hπ := Real.pi_pos
  have h1 : (2 * Real.pi * (2 * s + T'))⁻¹ ≤
      (2 * Real.pi * (4 * s / (4 - c) + T' + 4 * s / (4 - c)))⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith)
  have h2 : 16 / 25 ≤ (4 / (4 - c)) ^ 2 := by nlinarith
  exact mul_le_mul h2 h1 (by positivity) (by positivity)

end KPZ.SHF.TheoremCProof
