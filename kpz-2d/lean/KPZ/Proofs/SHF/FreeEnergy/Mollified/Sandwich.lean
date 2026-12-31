module

public import KPZ.Defs.Products
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The law of ends of the point-to-plane variable, and the Gaussian sandwich (Theorem 6.3, Step 5)

Source: `paper-shf/sections/06-fluctuations.tex:256-262` (Step 5 of the proof of Theorem 6.3
`t.moll`).

* `planeLaw S = δ_0 ⊗ p_S(y) dy`, the law of ends for which the mass is `∫ 𝒵_{0,S}(0,y) dy`
  (`lintegral_planeLaw`); it is a probability measure for `S > 0`.
* `plane_sandwich`: if `|g(y) - γS| ≤ M (1 + |y|/√(SA))` for all `y`, with `A ≥ 1` and `M ≥ 0`, then
  `|log ∫ p_S(y) e^{g(y)} dy - γS| ≤ 1 + M + 2M²/A`.

Departure from print: the paper uses the weight `(1 + |x| + |y|)^{1/2}` of Corollary 7.3 with
Young's inequality and the mass of the disk `|y| ≤ √S` for the lower bound; here the weight is
`1 + |x| + |y|` (Corollary 7.3 with `α = 1`), `M|y|/r ≤ |y|²/(8S) + 2SM²/r²`, and both bounds use
`p_S(y) e^{±|y|²/(8S)} = c_± p_{S_±}(y)` with `c_+ = 4/3`, `c_- = 4/5`. The conclusion is the same
up to constants.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.MollifiedEnds

/-- The law of ends `δ_0 ⊗ p_S(y) dy` of the point-to-plane variable. -/
@[expose] noncomputable def planeLaw (S : ℝ) : Measure (Plane × Plane) :=
  (volume.withDensity fun y : Plane => ENNReal.ofReal (heatKernel S y)).map
    fun y => ((0 : Plane), y)

theorem lintegral_planeLaw (S : ℝ) (f : Plane × Plane → ℝ≥0∞) :
    ∫⁻ z, f z ∂planeLaw S = ∫⁻ y, ENNReal.ofReal (heatKernel S y) * f (0, y) := by
  unfold planeLaw
  rw [(measurableEmbedding_prodMk_left (0 : Plane)).lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by unfold heatKernel; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rfl

theorem isProbabilityMeasure_planeLaw {S : ℝ} (hS : 0 < S) : IsProbabilityMeasure (planeLaw S) := by
  constructor
  have h := lintegral_planeLaw S fun _ => 1
  simp only [lintegral_const, mul_one, one_mul] at h
  rw [h, resolvent_lintegral_heatKernel hS]

/-- `p_S(y) e^{c|y|²/(8S)} = k p_{S'}(y)` for `c = ±1`. -/
private theorem heatKernel_mul_exp {S : ℝ} (hS : 0 < S) (c k S' : ℝ) (hS' : S' = 4 * S / (4 - c))
    (hk : k = 4 / (4 - c)) (hc : c < 4) (y : Plane) :
    heatKernel S y * Real.exp (c * ‖y‖ ^ 2 / (8 * S)) = k * heatKernel S' y := by
  subst hS' hk
  have h4 : 0 < 4 - c := by linarith
  unfold heatKernel
  rw [mul_assoc, ← Real.exp_add, ← mul_assoc]
  congr 1
  · field_simp
  · congr 1
    field_simp
    ring

private theorem lintegral_heatKernel_mul_exp {S : ℝ} (hS : 0 < S) (c : ℝ) (hc : c < 4) :
    ∫⁻ y, ENNReal.ofReal (heatKernel S y * Real.exp (c * ‖y‖ ^ 2 / (8 * S))) =
      ENNReal.ofReal (4 / (4 - c)) := by
  have h4 : 0 < 4 - c := by linarith
  simp_rw [heatKernel_mul_exp hS c _ _ rfl rfl hc]
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 / (4 - c))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    resolvent_lintegral_heatKernel (by positivity), mul_one]

/-- `M|y|/r ≤ |y|²/(8S) + 2M²/A` for `r = √(SA)`. -/
private theorem young_step {S A M u : ℝ} (hS : 0 < S) (hA : 0 < A) :
    M * (u / Real.sqrt (S * A)) ≤ u ^ 2 / (8 * S) + 2 * M ^ 2 / A := by
  have hr : 0 < Real.sqrt (S * A) := Real.sqrt_pos.2 (mul_pos hS hA)
  have hr2 : Real.sqrt (S * A) ^ 2 = S * A := Real.sq_sqrt (mul_pos hS hA).le
  set r := Real.sqrt (S * A)
  have h8 : Real.sqrt (8 * S) ^ 2 = 8 * S := Real.sq_sqrt (by positivity)
  have h8p : 0 < Real.sqrt (8 * S) := Real.sqrt_pos.2 (by positivity)
  have hab : M * (u / r) = 2 * (u / Real.sqrt (8 * S)) * (Real.sqrt (8 * S) * M / (2 * r)) := by
    field_simp
  have ha2 : (u / Real.sqrt (8 * S)) ^ 2 = u ^ 2 / (8 * S) := by rw [div_pow, h8]
  have hb2 : (Real.sqrt (8 * S) * M / (2 * r)) ^ 2 = 2 * M ^ 2 / A := by
    rw [div_pow, mul_pow, h8, mul_pow, hr2]
    field_simp
    ring
  rw [hab]
  nlinarith [sq_nonneg (u / Real.sqrt (8 * S) - Real.sqrt (8 * S) * M / (2 * r))]

/-- **The Gaussian sandwich.** -/
theorem plane_sandwich {S A M γ : ℝ} (hS : 0 < S) (hA : 1 ≤ A) {g : Plane → ℝ}
    (hb : ∀ y, |g y - γ * S| ≤ M * (1 + ‖y‖ / Real.sqrt (S * A))) :
    |Real.log (∫⁻ y, ENNReal.ofReal (heatKernel S y) * ENNReal.ofReal (Real.exp (g y))).toReal -
      γ * S| ≤ 1 + M + 2 * M ^ 2 / A := by
  have hA0 : 0 < A := by linarith
  set B := M + 2 * M ^ 2 / A with hB
  have hup (y : Plane) : g y ≤ γ * S + B + 1 * ‖y‖ ^ 2 / (8 * S) := by
    have h1 := (abs_le.1 (hb y)).2
    rw [mul_add, mul_one] at h1
    have h2 := young_step (M := M) (u := ‖y‖) hS hA0
    have h3 : 1 * ‖y‖ ^ 2 / (8 * S) = ‖y‖ ^ 2 / (8 * S) := by ring
    rw [h3, hB]
    linarith
  have hlo (y : Plane) : γ * S - B + (-1) * ‖y‖ ^ 2 / (8 * S) ≤ g y := by
    have h1 := (abs_le.1 (hb y)).1
    rw [mul_add, mul_one] at h1
    have h2 := young_step (M := M) (u := ‖y‖) hS hA0
    have h3 : (-1) * ‖y‖ ^ 2 / (8 * S) = -(‖y‖ ^ 2 / (8 * S)) := by ring
    rw [h3, hB]
    linarith
  set L := ∫⁻ y, ENNReal.ofReal (heatKernel S y) * ENNReal.ofReal (Real.exp (g y)) with hL
  have hbound (c : ℝ) (hc : c < 4) (a : ℝ) :
      ∫⁻ y, ENNReal.ofReal (heatKernel S y) * ENNReal.ofReal (Real.exp (a + c * ‖y‖ ^ 2 / (8 * S)))
        = ENNReal.ofReal (Real.exp a * (4 / (4 - c))) := by
    have he (y : Plane) : ENNReal.ofReal (heatKernel S y) *
        ENNReal.ofReal (Real.exp (a + c * ‖y‖ ^ 2 / (8 * S))) =
        ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (heatKernel S y * Real.exp (c * ‖y‖ ^ 2 / (8 * S))) := by
      rw [← ENNReal.ofReal_mul (by unfold heatKernel; positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel_mul_exp hS c hc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hLup : L ≤ ENNReal.ofReal (Real.exp (γ * S + B) * (4 / (4 - 1))) := by
    rw [← hbound 1 (by norm_num)]
    refine lintegral_mono fun y => ?_
    gcongr
    exact hup y
  have hLlo : ENNReal.ofReal (Real.exp (γ * S - B) * (4 / (4 - -1))) ≤ L := by
    rw [← hbound (-1) (by norm_num)]
    refine lintegral_mono fun y => ?_
    gcongr
    exact hlo y
  have hpos : 0 < Real.exp (γ * S - B) * (4 / (4 - -1)) := by positivity
  have hLtop : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLup
  have hLr_lo : Real.exp (γ * S - B) * (4 / (4 - -1)) ≤ L.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hLtop).1 hLlo
  have hLr_up : L.toReal ≤ Real.exp (γ * S + B) * (4 / (4 - 1)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hLup
  have hLpos : 0 < L.toReal := hpos.trans_le hLr_lo
  have hlog_up := Real.log_le_log hLpos hLr_up
  have hlog_lo := Real.log_le_log hpos hLr_lo
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog_up hlog_lo
  have c1 : Real.log (4 / (4 - 1)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / (4 - 1))
    linarith
  have c2 : -1 ≤ Real.log (4 / (4 - -1)) := by
    have he : Real.exp (-1) ≤ 4 / (4 - -1) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have h2 := Real.add_one_le_exp 1
      norm_num at h2 ⊢
      linarith
    exact (Real.le_log_iff_exp_le (by norm_num)).2 he
  rw [abs_le]
  constructor <;> linarith

end KPZ.SHF.MollifiedEnds
