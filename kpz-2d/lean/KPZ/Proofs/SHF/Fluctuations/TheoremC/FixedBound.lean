module

public import KPZ.Defs.SHF.Kernels
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Bridge

/-!
# Theorem C(d) of the SHF paper: the gain at a long smoothing time, pathwise

Source: `paper-shf/sections/06-fluctuations.tex:49-62`.

At a sample point where the kernels `K^{Z,1}_{s,T-s}(x,y)` are positive and finite, with
`s = B - 1`, `T' = T - 2s`, and `G^*(x,y) = G^{Z,1}_{s,T-s}(x,y)`:

* `gain_two_sided`: if `a₁ - (|x|²+|y|²)/(8B) ≤ G^*(x,y) ≤ a₂ + (|x|²+|y|²)/(8B)` for all `x, y`,
  then `a₁ - log(25/16) ≤ G^{Z,B}_{0,T}(0,0) ≤ a₂ + log(16/9)` (by (e.fixed) and the weights of
  `Bridge.lean`);
* `young_bounds`: `|G^*(x,y) - c| ≤ M(1 + |x|/r + |y|/r)` gives such bounds with
  `a = c ± (M + 4BM²/r²)` (Young's inequality `M|x|/r ≤ |x|²/(8B) + 2BM²/r²`);
* `gain_abs_le`: together, `|G^{Z,B}_{0,T}(0,0) - c| ≤ M + 4BM²/r² + log 2`.

The paper writes the supremum with the weight `(1+|x|+|y|)^{1/2}` and Young's inequality with the
exponents `4, 4/3`; the weight `1+|x|+|y|` (Proposition 2.4(vi) with `α = 1`) and the exponents
`2, 2` give the same bound in `L^p` (`M²/A` in place of `Σ^{4/3}A`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- A positive finite kernel is `p_{t-s}(y-x) e^{G}`. -/
theorem flowKernel_eq_exp (Z : Flow Ω) {b s t : ℝ} (hst : s < t) (x y : Plane) (ω : Ω)
    (h : 0 < flowKernel Z b s t x y ω ∧ flowKernel Z b s t x y ω < ⊤) :
    flowKernel Z b s t x y ω =
      ENNReal.ofReal (heatKernel (t - s) (y - x) * Real.exp (flowGain Z b s t x y ω)) := by
  have hp := hk_pos (sub_pos.2 hst) (y - x)
  have hK := ENNReal.toReal_pos h.1.ne' h.2.ne
  rw [flowGain, Real.exp_log (div_pos hK hp), mul_div_cancel₀ _ hp.ne', ENNReal.ofReal_toReal h.2.ne]

/-- **The two-sided bound**, given bounds on `G^*` with Gaussian slack. -/
theorem gain_two_sided {Z : Flow Ω} (hZ : IsRandomFlow Z) {B T a₁ a₂ : ℝ} {ω : Ω} (hB : 1 < B)
    (hT : 2 * B < T)
    (hfin : ∀ x y, 0 < flowKernel Z 1 (B - 1) (T - (B - 1)) x y ω ∧
      flowKernel Z 1 (B - 1) (T - (B - 1)) x y ω < ⊤)
    (hup : ∀ x y, flowGain Z 1 (B - 1) (T - (B - 1)) x y ω ≤ a₂ + (‖x‖ ^ 2 + ‖y‖ ^ 2) / (8 * B))
    (hlo : ∀ x y, a₁ - (‖x‖ ^ 2 + ‖y‖ ^ 2) / (8 * B) ≤ flowGain Z 1 (B - 1) (T - (B - 1)) x y ω) :
    a₁ - Real.log (25 / 16) ≤ flowGain Z B 0 T 0 0 ω ∧
      flowGain Z B 0 T 0 0 ω ≤ a₂ + Real.log (16 / 9) := by
  set s := B - 1 with hs_def
  have hs : 0 < s := by linarith
  set T' := T - s - s with hT'_def
  have hT' : 0 < T' := by linarith
  have hsB : s ≤ B := by linarith
  have h2 : 2 * s + T' = T := by rw [hT'_def]; ring
  have hst : s < T - s := by linarith
  have hKz : ∀ z : Plane × Plane, flowKernel Z 1 s (T - s) z.1 z.2 ω =
      ENNReal.ofReal (heatKernel T' (z.2 - z.1) *
        Real.exp (flowGain Z 1 s (T - s) z.1 z.2 ω)) := fun z =>
    flowKernel_eq_exp Z hst z.1 z.2 ω (hfin z.1 z.2)
  have hcomp := flowKernel_compose hZ hB hT ω
  rw [← hs_def] at hcomp
  simp_rw [hKz] at hcomp
  have hpT := hk_pos (by linarith : (0 : ℝ) < T) (0 : Plane)
  -- upper bound on the kernel
  have hU : flowKernel Z B 0 T 0 0 ω ≤
      ENNReal.ofReal (Real.exp a₂) * ENNReal.ofReal (16 / 9 * heatKernel T 0) := by
    calc flowKernel Z B 0 T 0 0 ω
        ≤ ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp a₂) *
            (ENNReal.ofReal (heatKernel s z.1 * heatKernel s z.2) *
              ENNReal.ofReal (heatKernel T' (z.2 - z.1) *
                Real.exp (1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (8 * B)))) := by
          rw [hcomp]
          refine lintegral_mono fun z => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) (by simp)
          have hp := hk_pos hT' (z.2 - z.1)
          rw [mul_left_comm, ← Real.exp_add, one_mul]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hup z.1 z.2)) hp.le
      _ = ENNReal.ofReal (Real.exp a₂) * ∫⁻ z : Plane × Plane,
            ENNReal.ofReal (heatKernel s z.1 * heatKernel s z.2) *
              ENNReal.ofReal (heatKernel T' (z.2 - z.1) *
                Real.exp (1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (8 * B))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          rw [← h2]
          gcongr
          exact lintegral_bridge_upper hs hT' hsB
  -- lower bound on the kernel
  have hL : ENNReal.ofReal (Real.exp a₁) * ENNReal.ofReal (16 / 25 * heatKernel T 0) ≤
      flowKernel Z B 0 T 0 0 ω := by
    calc ENNReal.ofReal (Real.exp a₁) * ENNReal.ofReal (16 / 25 * heatKernel T 0)
        ≤ ENNReal.ofReal (Real.exp a₁) * ∫⁻ z : Plane × Plane,
            ENNReal.ofReal (heatKernel s z.1 * heatKernel s z.2) *
              ENNReal.ofReal (heatKernel T' (z.2 - z.1) *
                Real.exp (-1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (8 * B))) := by
          rw [← h2]
          gcongr
          exact lintegral_bridge_lower hs hT' hsB
      _ = ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp a₁) *
            (ENNReal.ofReal (heatKernel s z.1 * heatKernel s z.2) *
              ENNReal.ofReal (heatKernel T' (z.2 - z.1) *
                Real.exp (-1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (8 * B)))) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ flowKernel Z B 0 T 0 0 ω := by
          rw [hcomp]
          refine lintegral_mono fun z => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) (by simp)
          have hp := hk_pos hT' (z.2 - z.1)
          rw [mul_left_comm, ← Real.exp_add, neg_one_mul, neg_div, ← sub_eq_add_neg]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hlo z.1 z.2)) hp.le
  have hUfin : flowKernel Z B 0 T 0 0 ω < ⊤ := hU.trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at hU hL
  have hLpos : 0 < Real.exp a₁ * (16 / 25 * heatKernel T 0) := by positivity
  have hU' := (ENNReal.toReal_le_toReal hUfin.ne ENNReal.ofReal_ne_top).2 hU
  have hL' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hUfin.ne).2 hL
  rw [ENNReal.toReal_ofReal (by positivity)] at hU' hL'
  have hKpos : 0 < (flowKernel Z B 0 T 0 0 ω).toReal := lt_of_lt_of_le hLpos hL'
  unfold flowGain
  rw [sub_zero, sub_zero]
  constructor
  · rw [Real.le_log_iff_exp_le (div_pos hKpos hpT), Real.exp_sub, Real.exp_log (by norm_num),
      le_div_iff₀ hpT, div_div_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    nlinarith
  · rw [Real.log_le_iff_le_exp (div_pos hKpos hpT), Real.exp_add, Real.exp_log (by norm_num),
      div_le_iff₀ hpT]
    nlinarith

/-- **Young's inequality**: a sup bound with linear weight gives Gaussian slack. -/
theorem young_bounds {g : Plane → Plane → ℝ} {c M r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (hM : ∀ x y, |g x y - c| ≤ M * (1 + ‖x‖ / r + ‖y‖ / r)) (x y : Plane) :
    g x y ≤ c + (M + 4 * B * M ^ 2 / r ^ 2) + (‖x‖ ^ 2 + ‖y‖ ^ 2) / (8 * B) ∧
      c - (M + 4 * B * M ^ 2 / r ^ 2) - (‖x‖ ^ 2 + ‖y‖ ^ 2) / (8 * B) ≤ g x y := by
  have hy : ∀ u : ℝ, M * (u / r) ≤ u ^ 2 / (8 * B) + 2 * B * M ^ 2 / r ^ 2 := by
    intro u
    have key : u ^ 2 / (8 * B) + 2 * B * M ^ 2 / r ^ 2 - M * (u / r) =
        (u - 4 * B * M / r) ^ 2 / (8 * B) := by
      field_simp
      ring
    have : 0 ≤ (u - 4 * B * M / r) ^ 2 / (8 * B) := by positivity
    linarith
  have h := hM x y
  have h1 := hy ‖x‖
  have h2 := hy ‖y‖
  have hexp : M * (1 + ‖x‖ / r + ‖y‖ / r) = M + M * (‖x‖ / r) + M * (‖y‖ / r) := by ring
  rw [hexp] at h
  rw [abs_le] at h
  have e : (‖x‖ ^ 2 + ‖y‖ ^ 2) / (8 * B) = ‖x‖ ^ 2 / (8 * B) + ‖y‖ ^ 2 / (8 * B) := add_div _ _ _
  rw [e]
  have e2 : 4 * B * M ^ 2 / r ^ 2 = 2 * B * M ^ 2 / r ^ 2 + 2 * B * M ^ 2 / r ^ 2 := by ring
  rw [e2]
  constructor <;> linarith [h.1, h.2]

/-- **`|G^{Z,B}_{0,T}(0,0) - c| ≤ M + 4BM²/r² + log 2`.** -/
theorem gain_abs_le {Z : Flow Ω} (hZ : IsRandomFlow Z) {B T c M r : ℝ} {ω : Ω} (hB : 1 < B)
    (hT : 2 * B < T) (hr : 0 < r)
    (hfin : ∀ x y, 0 < flowKernel Z 1 (B - 1) (T - (B - 1)) x y ω ∧
      flowKernel Z 1 (B - 1) (T - (B - 1)) x y ω < ⊤)
    (hM : ∀ x y, |flowGain Z 1 (B - 1) (T - (B - 1)) x y ω - c| ≤
      M * (1 + ‖x‖ / r + ‖y‖ / r)) :
    |flowGain Z B 0 T 0 0 ω - c| ≤ M + 4 * B * M ^ 2 / r ^ 2 + Real.log 2 := by
  have hB0 : 0 < B := by linarith
  have h := gain_two_sided hZ hB hT hfin (a₂ := c + (M + 4 * B * M ^ 2 / r ^ 2))
    (a₁ := c - (M + 4 * B * M ^ 2 / r ^ 2))
    (fun x y => (young_bounds hr hB0 hM x y).1) (fun x y => (young_bounds hr hB0 hM x y).2)
  have l1 : Real.log (16 / 9) ≤ Real.log 2 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have l2 : Real.log (25 / 16) ≤ Real.log 2 :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

end KPZ.SHF.TheoremCProof
