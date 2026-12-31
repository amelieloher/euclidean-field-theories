module

public import KPZ.Statements.Weak.TwoPoints
import KPZ.Proofs.Weak.TwoPoints.KernelBounds
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec06.Expansion.FreeLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Paper 1, Remark 6.7: the density `p_1(y) p_1(z) a(y,z)` is integrable

By Tonelli, `∫∫ p_1(y) p_1(z) |a(y,z)| ≤ ∫_1^∞ J(σ) dσ` with
`J(σ) = ∫∫ p_1(y) p_1(z) |integrand|`. For `σ ≥ 2` each kernel of `(e.ex.a)` is
`p_{2σ}(0) + O(σ⁻²(1 + |y|² + |z|²))` (`06-expansion.tex:77`), and for `1 < σ < 2` the first kernel
`p_{2(σ-1)}(y - z)` has mass one in `z`. So `J(σ) ≤ K σ⁻²`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints

private theorem measurable_heat : Measurable (fun z : ℝ × Plane => heatKernel z.1 z.2) :=
  resolvent_measurable_heatKernel

private theorem measurable_heat_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → Plane}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => heatKernel (f a) (g a)) :=
  measurable_heat.comp (hf.prodMk hg)

theorem measurable_integrand : Measurable (fun q : (Plane × Plane) × ℝ => integrand q.1 q.2) := by
  unfold integrand
  have h1 : Measurable (fun q : (Plane × Plane) × ℝ => heatKernel (2 * (q.2 - 1)) (q.1.1 - q.1.2)) :=
    measurable_heat_comp (measurable_const.mul (measurable_snd.sub measurable_const))
      (measurable_fst.fst.sub measurable_fst.snd)
  have h2 : Measurable (fun q : (Plane × Plane) × ℝ => heatKernel (2 * q.2 - 1) q.1.1) :=
    measurable_heat_comp ((measurable_const.mul measurable_snd).sub measurable_const)
      measurable_fst.fst
  have h3 : Measurable (fun q : (Plane × Plane) × ℝ => heatKernel (2 * q.2 - 1) q.1.2) :=
    measurable_heat_comp ((measurable_const.mul measurable_snd).sub measurable_const)
      measurable_fst.snd
  have h4 : Measurable (fun q : (Plane × Plane) × ℝ => heatKernel (2 * q.2) 0) :=
    measurable_heat_comp (measurable_const.mul measurable_snd) measurable_const
  exact ((h1.sub (measurable_const.mul h2)).sub (measurable_const.mul h3)).add
    (measurable_const.mul h4)

private theorem measurable_p1 : Measurable (heatKernel 1) :=
  measurable_heat.comp (measurable_const.prodMk measurable_id)

/-- The weighted mass `M = ∫ p_1(y) (1 + |y|²) dy` is finite. -/
theorem lintegral_moment_lt_top :
    ∫⁻ y : Plane, ENNReal.ofReal (heatKernel 1 y * (1 + ‖y‖ ^ 2)) < ⊤ := by
  have hsplit : ∀ y : Plane, ENNReal.ofReal (heatKernel 1 y * (1 + ‖y‖ ^ 2)) =
      ENNReal.ofReal (heatKernel 1 y) + ENNReal.ofReal (heatKernel 1 y) * ENNReal.ofReal (‖y‖ ^ 2) :=
    fun y => by
      rw [mul_add, mul_one, ENNReal.ofReal_add (heatKernel_nonneg zero_le_one y)
        (mul_nonneg (heatKernel_nonneg zero_le_one y) (sq_nonneg _)),
        ENNReal.ofReal_mul (heatKernel_nonneg zero_le_one y)]
  simp_rw [hsplit]
  rw [lintegral_add_left measurable_p1.ennreal_ofReal, resolvent_lintegral_heatKernel one_pos]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩
  have hi := (Expansion.freePositionLaw_secondMoment one_pos).1.hasFiniteIntegral
  unfold HasFiniteIntegral Expansion.freePositionLaw at hi
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_p1.ennreal_ofReal (by fun_prop)] at hi
  refine lt_of_le_of_lt (le_of_eq ?_) hi
  congr 1
  funext y
  simp only [Pi.mul_apply, Real.enorm_eq_ofReal (sq_nonneg ‖y‖)]

private theorem lintegral_shift_heat {t : ℝ} (ht : 0 < t) (y : Plane) :
    ∫⁻ z : Plane, ENNReal.ofReal (heatKernel t (y - z)) = 1 := by
  rw [lintegral_sub_left_eq_self (fun x => ENNReal.ofReal (heatKernel t x)) y]
  exact resolvent_lintegral_heatKernel ht

/-- The near-diagonal term: `∫∫ p_1(y) p_1(z) p_t(y - z) ≤ 1`. -/
theorem lintegral_near_le {t : ℝ} (ht : 0 < t) :
    ∫⁻ p : Plane × Plane, ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2 *
      heatKernel t (p.1 - p.2)) ≤ 1 := by
  have hb : ∀ p : Plane × Plane, ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2 *
      heatKernel t (p.1 - p.2)) ≤ ENNReal.ofReal (heatKernel 1 p.1) *
      ENNReal.ofReal (heatKernel t (p.1 - p.2)) := fun p => by
    rw [← ENNReal.ofReal_mul (heatKernel_nonneg zero_le_one _)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := heatKernel_le_inv one_pos p.2
    have h2 : (2 * Real.pi * 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])
    have h0 := heatKernel_nonneg zero_le_one p.1
    have h3 := heatKernel_nonneg ht.le (p.1 - p.2)
    have h4 := heatKernel_nonneg zero_le_one p.2
    calc heatKernel 1 p.1 * heatKernel 1 p.2 * heatKernel t (p.1 - p.2)
        ≤ heatKernel 1 p.1 * 1 * heatKernel t (p.1 - p.2) := by gcongr; linarith
      _ = _ := by ring
  refine (lintegral_mono hb).trans ?_
  have hm : Measurable (fun p : Plane × Plane => ENNReal.ofReal (heatKernel 1 p.1) *
      ENNReal.ofReal (heatKernel t (p.1 - p.2))) :=
    (measurable_heat_comp measurable_const measurable_fst).ennreal_ofReal.mul
      (measurable_heat_comp measurable_const (measurable_fst.sub measurable_snd)).ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hin : ∀ y : Plane, ∫⁻ z : Plane, ENNReal.ofReal (heatKernel 1 y) *
      ENNReal.ofReal (heatKernel t (y - z)) = ENNReal.ofReal (heatKernel 1 y) := fun y => by
    have hmz : Measurable (fun z : Plane => ENNReal.ofReal (heatKernel t (y - z))) :=
      (measurable_heat_comp measurable_const (measurable_const.sub measurable_id)).ennreal_ofReal
    rw [lintegral_const_mul _ hmz, lintegral_shift_heat ht, mul_one]
  simp_rw [hin]
  rw [resolvent_lintegral_heatKernel one_pos]

/-- The weighted mass `M = ∫ p_1(y) (1 + |y|²) dy`. -/
noncomputable def momentMass : ℝ≥0∞ := ∫⁻ y : Plane, ENNReal.ofReal (heatKernel 1 y * (1 + ‖y‖ ^ 2))

private theorem measurable_moment :
    Measurable (fun y : Plane => ENNReal.ofReal (heatKernel 1 y * (1 + ‖y‖ ^ 2))) :=
  (measurable_p1.mul (measurable_const.add (measurable_norm.pow_const 2))).ennreal_ofReal

private theorem lintegral_moment_prod :
    ∫⁻ p : Plane × Plane, ENNReal.ofReal (heatKernel 1 p.1 * (1 + ‖p.1‖ ^ 2)) *
      ENNReal.ofReal (heatKernel 1 p.2 * (1 + ‖p.2‖ ^ 2)) = momentMass * momentMass := by
  rw [Measure.volume_eq_prod]
  exact lintegral_prod_mul measurable_moment.aemeasurable measurable_moment.aemeasurable

private theorem weight_eq (p : Plane × Plane) (σ : ℝ) :
    ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2) * ‖integrand p σ‖ₑ =
      ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2 * |integrand p σ|) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg
    (heatKernel_nonneg zero_le_one _) (heatKernel_nonneg zero_le_one _))]

private theorem moment_split (p : Plane × Plane) :
    heatKernel 1 p.1 * heatKernel 1 p.2 * ((1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) =
      heatKernel 1 p.1 * (1 + ‖p.1‖ ^ 2) * (heatKernel 1 p.2 * (1 + ‖p.2‖ ^ 2)) := by ring

/-- `J(σ) ≤ K σ⁻²` for `σ > 1`, with `K = 4 (1 + 10 M²)`. -/
theorem lintegral_integrand_le {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ p : Plane × Plane, ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2) *
      ‖integrand p σ‖ₑ ≤ 4 * (1 + 10 * (momentMass * momentMass)) * ENNReal.ofReal ((σ ^ 2)⁻¹) := by
  simp_rw [weight_eq]
  have hP (p : Plane × Plane) : 0 ≤ heatKernel 1 p.1 * heatKernel 1 p.2 :=
    mul_nonneg (heatKernel_nonneg zero_le_one _) (heatKernel_nonneg zero_le_one _)
  have hm (p : Plane × Plane) : 0 ≤ heatKernel 1 p.1 * (1 + ‖p.1‖ ^ 2) :=
    mul_nonneg (heatKernel_nonneg zero_le_one _) (by positivity)
  have hm' (p : Plane × Plane) : 0 ≤ heatKernel 1 p.2 * (1 + ‖p.2‖ ^ 2) :=
    mul_nonneg (heatKernel_nonneg zero_le_one _) (by positivity)
  set M2 := momentMass * momentMass
  rcases le_or_gt 2 σ with h2 | h2
  · -- far from `σ = 1`
    have hb : ∀ p : Plane × Plane, ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2 *
        |integrand p σ|) ≤ ENNReal.ofReal (10 * (σ ^ 2)⁻¹) *
        (ENNReal.ofReal (heatKernel 1 p.1 * (1 + ‖p.1‖ ^ 2)) *
          ENNReal.ofReal (heatKernel 1 p.2 * (1 + ‖p.2‖ ^ 2))) := fun p => by
      rw [← ENNReal.ofReal_mul (hm p), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_left (abs_integrand_le_far h2 p) (hP p)
      exact h.trans (le_of_eq (by ring))
    refine (lintegral_mono hb).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_moment_prod,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc 10 * ENNReal.ofReal (σ ^ 2)⁻¹ * M2 = ENNReal.ofReal (σ ^ 2)⁻¹ * (10 * M2) := by ring
      _ ≤ ENNReal.ofReal (σ ^ 2)⁻¹ * (4 * (1 + 10 * M2)) := by
          refine mul_le_mul' le_rfl ?_
          calc 10 * M2 ≤ 1 + 10 * M2 := le_add_self
            _ ≤ 4 * (1 + 10 * M2) := le_mul_of_one_le_left' (by norm_num)
      _ = _ := by ring
  · -- near `σ = 1`
    have hb : ∀ p : Plane × Plane, ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2 *
        |integrand p σ|) ≤ ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2 *
          heatKernel (2 * (σ - 1)) (p.1 - p.2)) +
        5 * (ENNReal.ofReal (heatKernel 1 p.1 * (1 + ‖p.1‖ ^ 2)) *
          ENNReal.ofReal (heatKernel 1 p.2 * (1 + ‖p.2‖ ^ 2))) := fun p => by
      rw [← ENNReal.ofReal_mul (hm p), ← ENNReal.ofReal_ofNat 5,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (mul_nonneg (hP p)
          (heatKernel_nonneg (by linarith) _)) (mul_nonneg (by norm_num)
          (mul_nonneg (hm p) (hm' p)))]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_left (abs_integrand_le_near hσ.le p) (hP p)
      refine h.trans (le_of_eq ?_)
      rw [mul_add, ← moment_split]
      ring
    refine (lintegral_mono hb).trans ?_
    have hmeas : Measurable (fun p : Plane × Plane => ENNReal.ofReal (heatKernel 1 p.1 *
        heatKernel 1 p.2 * heatKernel (2 * (σ - 1)) (p.1 - p.2))) :=
      (((measurable_p1.comp measurable_fst).mul (measurable_p1.comp measurable_snd)).mul
        (measurable_heat_comp measurable_const (measurable_fst.sub measurable_snd))).ennreal_ofReal
    rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ (by norm_num), lintegral_moment_prod]
    have hn := lintegral_near_le (t := 2 * (σ - 1)) (by linarith)
    have hq : 1 ≤ 4 * ENNReal.ofReal (σ ^ 2)⁻¹ := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      nlinarith
    calc _ ≤ 1 + 5 * M2 := add_le_add hn le_rfl
      _ ≤ (1 + 10 * M2) * 1 := by
          rw [mul_one]
          gcongr
          norm_num
      _ ≤ (1 + 10 * M2) * (4 * ENNReal.ofReal (σ ^ 2)⁻¹) := by gcongr
      _ = _ := by ring

/-- **The density `p_1(y) p_1(z) a(y,z)` of Remark 6.7 is integrable** on `(ℝ²)²`
(`paper-weak/sections/06-expansion.tex:72-77`). -/
public theorem integrable_twoPointsDensity : Integrable twoPointsDensity := by
  let D : Plane × Plane → ℝ := fun p => heatKernel 1 p.1 * heatKernel 1 p.2 *
    ∫ σ in Ioi (1 : ℝ), integrand p σ
  have hD : twoPointsDensity = D ∘ MeasurableEquiv.finTwoArrow := rfl
  rw [hD, (volume_preserving_finTwoArrow Plane).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  have hmeasK : StronglyMeasurable (fun p : Plane × Plane => ∫ σ in Ioi (1 : ℝ), integrand p σ) :=
    measurable_integrand.stronglyMeasurable.integral_prod_right'
  have hmeasP : Measurable (fun p : Plane × Plane => heatKernel 1 p.1 * heatKernel 1 p.2) :=
    (measurable_p1.comp measurable_fst).mul (measurable_p1.comp measurable_snd)
  refine ⟨(hmeasP.stronglyMeasurable.mul hmeasK).aestronglyMeasurable, ?_⟩
  have hgm : Measurable (fun q : (Plane × Plane) × ℝ =>
      ENNReal.ofReal (heatKernel 1 q.1.1 * heatKernel 1 q.1.2) * ‖integrand q.1 q.2‖ₑ) :=
    (hmeasP.comp measurable_fst).ennreal_ofReal.mul measurable_integrand.enorm
  have hpt : ∀ p : Plane × Plane, ‖D p‖ₑ ≤ ∫⁻ σ in Ioi (1 : ℝ),
      ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2) * ‖integrand p σ‖ₑ := fun p => by
    have h0 : 0 ≤ heatKernel 1 p.1 * heatKernel 1 p.2 :=
      mul_nonneg (heatKernel_nonneg zero_le_one _) (heatKernel_nonneg zero_le_one _)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [D]
    rw [enorm_mul, Real.enorm_eq_ofReal h0]
    exact mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)
  unfold HasFiniteIntegral
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_lintegral_swap hgm.aemeasurable]
  refine (setLIntegral_mono' measurableSet_Ioi fun σ hσ => lintegral_integrand_le hσ).trans_lt ?_
  rw [lintegral_const_mul' _ _ (by
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩)
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top lintegral_moment_lt_top.ne
      lintegral_moment_lt_top.ne))]
  refine ENNReal.mul_lt_top ?_ ?_
  · have hM := lintegral_moment_lt_top
    change momentMass < ⊤ at hM
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
      ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hM hM)⟩)
  · have hi := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).hasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq ?_) hi
    refine setLIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (zero_le_one.trans (le_of_lt hσ)) _),
      Real.rpow_neg (zero_le_one.trans (le_of_lt hσ)), Real.rpow_two]

end KPZ.Weak.TwoPoints
