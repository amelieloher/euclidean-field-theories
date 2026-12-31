module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc13

/-!
# YMFlow.Lib.Misc.PF1

Shared with M4-M6 QuadApprox, moved unchanged except for the namespace,
from `YMFlow.M456.Proofs.LinearSolution`: `I0`, `box_bound` (`∫_kbox (1 + a g)⁻³ ≤ 8 I₀ (ab)⁻²` for a continuous
`g ≥ b‖k‖²`) with its helpers (`LinearSolution/Integral.lean`), and `rho a k = (1 + a|h(k)|²)⁻³`, `rho_nonneg`,
`continuous_rho`, `integral_rho_le` (`LinearSolution/Bound.lean`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

section

open MeasureTheory

/-- `I₀ = ∫_{ℝ⁴} (1 + ‖k‖)^{-6} dk`. -/
def I0 : ℝ := ∫ k : Dir → ℝ, (1 + ‖k‖) ^ (-6 : ℝ)

theorem finrank_dir : Module.finrank ℝ (Dir → ℝ) = 4 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem integrable_I0 : Integrable fun k : Dir → ℝ => (1 + ‖k‖) ^ (-6 : ℝ) :=
  integrable_one_add_norm (by rw [finrank_dir]; norm_num)

theorem integral_scale {s : ℝ} (hs : 0 < s) :
    ∫ k : Dir → ℝ, (1 + s * ‖k‖) ^ (-6 : ℝ) = (s ^ 4)⁻¹ * I0 := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Dir → ℝ)))
    (fun k : Dir → ℝ => (1 + ‖k‖) ^ (-6 : ℝ)) s
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, finrank_dir] at h
  rw [h, abs_of_pos (by positivity), smul_eq_mul]
  rfl

theorem pt_bound {a b s x g : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s = Real.sqrt (a * b)) (hx : 0 ≤ x)
    (hg : b * x ^ 2 ≤ g) : ((1 + a * g) ^ 3)⁻¹ ≤ 8 * (1 + s * x) ^ (-6 : ℝ) := by
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hss : s ^ 2 = a * b := by rw [hs, Real.sq_sqrt (by positivity)]
  have h1 : (1 + s * x) ^ 2 / 2 ≤ 1 + a * g := by
    have : a * (b * x ^ 2) ≤ a * g := mul_le_mul_of_nonneg_left hg ha.le
    nlinarith [sq_nonneg (s * x - 1)]
  have h2 : 0 < (1 + s * x) ^ 2 / 2 := by positivity
  have h3 : ((1 + s * x) ^ 2 / 2) ^ 3 ≤ (1 + a * g) ^ 3 := pow_le_pow_left₀ h2.le h1 3
  rw [Real.rpow_neg (by positivity), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc ((1 + a * g) ^ 3)⁻¹ ≤ (((1 + s * x) ^ 2 / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
    _ = 8 * ((1 + s * x) ^ 6)⁻¹ := by field_simp; ring

/-- `∫_kbox (1 + a g)^{-3} ≤ 8 I₀ (ab)^{-2}` for a continuous `g ≥ b‖k‖²` on `kbox`. -/
theorem box_bound {g : (Dir → ℝ) → ℝ} (hgc : Continuous g) {b : ℝ} (hb : 0 < b)
    (hlow : ∀ k ∈ kbox, b * ‖k‖ ^ 2 ≤ g k) {a : ℝ} (ha : 0 < a) :
    ∫ k in kbox, ((1 + a * g k) ^ 3)⁻¹ ≤ 8 * I0 / (a * b) ^ 2 := by
  set s := Real.sqrt (a * b)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hkb : IsCompact kbox := isCompact_Icc
  have hpos : ∀ k ∈ kbox, 0 < 1 + a * g k := fun k hk =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha.le ((by positivity : (0 : ℝ) ≤ b * ‖k‖ ^ 2).trans (hlow k hk)))
  have hint1 : IntegrableOn (fun k => ((1 + a * g k) ^ 3)⁻¹) kbox := by
    refine ContinuousOn.integrableOn_compact hkb ?_
    refine ContinuousOn.inv₀ ((continuous_const.add (continuous_const.mul hgc)).pow 3).continuousOn
      fun k hk => pow_ne_zero 3 (hpos k hk).ne'
  have hint2 : Integrable fun k : Dir → ℝ => 8 * (1 + s * ‖k‖) ^ (-6 : ℝ) := by
    have h := (integrable_I0.comp_smul hs.ne').const_mul 8
    refine h.congr (Filter.Eventually.of_forall fun k => ?_)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  calc ∫ k in kbox, ((1 + a * g k) ^ 3)⁻¹ ≤ ∫ k in kbox, 8 * (1 + s * ‖k‖) ^ (-6 : ℝ) :=
        setIntegral_mono_on hint1 hint2.integrableOn measurableSet_Icc fun k hk =>
          pt_bound ha hb rfl (norm_nonneg k) (hlow k hk)
    _ ≤ ∫ k, 8 * (1 + s * ‖k‖) ^ (-6 : ℝ) :=
        setIntegral_le_integral hint2 (Filter.Eventually.of_forall fun k => by positivity)
    _ = 8 * I0 / (a * b) ^ 2 := by
        rw [integral_const_mul, integral_scale hs]
        have : s ^ 4 = (a * b) ^ 2 := by
          rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
        rw [this]; field_simp

end

section

open MeasureTheory

/-- `(1 + a|h(k)|²)⁻³`. -/
def rho (a : ℝ) (k : Dir → ℝ) : ℝ := ((1 + a * hsq k) ^ 3)⁻¹

theorem rho_nonneg {a : ℝ} (ha : 0 ≤ a) (k : Dir → ℝ) : 0 ≤ rho a k := by
  have := hsq_nonneg k; unfold rho; positivity

theorem continuous_rho {a : ℝ} (ha : 0 ≤ a) : Continuous (rho a) := by
  unfold rho
  have hc : Continuous fun k => (1 + a * hsq k) ^ 3 :=
    (continuous_const.add (continuous_const.mul continuous_hsq)).pow 3
  refine hc.inv₀ fun k => ?_
  have := mul_nonneg ha (hsq_nonneg k)
  exact pow_ne_zero 3 (by linarith)

theorem integral_rho_le {a : ℝ} (ha : 0 < a) :
    ∫ k in kbox, rho a k ≤ 8 * I0 / (a * (4 / Real.pi ^ 2)) ^ 2 :=
  box_bound continuous_hsq (by positivity) (fun _ hk => hsq_lower hk) ha

end

end YMFlow.Lib.Misc
