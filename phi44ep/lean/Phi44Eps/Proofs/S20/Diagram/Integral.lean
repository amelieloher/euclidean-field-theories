module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Foundations.GammaTwo.Kernel
import Phi44Eps.Proofs.S19.Constant.Radial
import Phi44Eps.Proofs.S19.Constant.Single
import Phi44Eps.Proofs.S20.Diagram.Dominated
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The integral `I(s)` of the diagram

Paper `paper/phi44eps.tex`, lines 9135–9141 and (e.lower.smallp), line 9156. The target is `diagramIntegral`. The integrand is the product of the factors `e^{-|p_i|^α}/|p_i|^α`; it and
its increment in `α` are dominated by `majorant`. The first equation is scaling. For the part `|p₁| ≤ b` the integral over `p₂` is bounded by (e.upper.single), and
`|p₁|^{3-3α}(1 + log(1/|p₁|)) ≤ 6 |p₁|^{-2}` for `|p₁| ≤ 1`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace LowerDiagram

private theorem alpha_mem {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) : alphaExp ε ∈ Icc (3 / 2 : ℝ) (8 / 5) := by
  unfold alphaExp; constructor <;> linarith

private theorem ae_pos' : ∀ᵐ p : Space × Space, 0 < ‖p.1‖ ∧ 0 < ‖p.2‖ ∧ 0 < ‖-p.1 - p.2‖ := by
  filter_upwards [GammaTwo.ae_pos] with p ⟨h1, h2, h3⟩
  exact ⟨h1, h2, by rwa [← neg_add', norm_neg]⟩

private theorem measurable_integrand (α s : ℝ) : Measurable (diagramIntegrand α s) := by unfold diagramIntegrand; fun_prop

private theorem integrand_nonneg (α s : ℝ) (p : Space × Space) : 0 ≤ diagramIntegrand α s p := by unfold diagramIntegrand; positivity

private theorem integrand_eq (α : ℝ) (p : Space × Space) : diagramIntegrand α 1 p = factor α ‖p.1‖ * factor α ‖p.2‖ * factor α ‖-p.1 - p.2‖ := by
  rw [factor, factor, factor, div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, diagramIntegrand]
  congr 2
  ring

private theorem integrable_one {α : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) : Integrable (diagramIntegrand α 1) := by
  refine (integrable_majorant.const_mul 1000000).mono' (measurable_integrand α 1).aestronglyMeasurable ?_
  filter_upwards [ae_pos'] with p ⟨h1, h2, h3⟩
  rw [Real.norm_of_nonneg (integrand_nonneg α 1 p), integrand_eq]
  have w1 := weight_nonneg h1.le
  have w2 := weight_nonneg h2.le
  calc _ ≤ 100 * weight ‖p.1‖ * (100 * weight ‖p.2‖) * (100 * weight ‖-p.1 - p.2‖) :=
        mul_le_mul (mul_le_mul (factor_le hα h1) (factor_le hα h2) (factor_nonneg α h2.le) (by positivity)) (factor_le hα h3) (factor_nonneg α h3.le) (by positivity)
    _ = _ := by rw [majorant]; ring

/-! ### Scaling -/

private theorem integrand_scale {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (p : Space × Space) :
    diagramIntegrand α s p = s ^ 3 * diagramIntegrand α 1 (s ^ α⁻¹ • p) := by
  have hc : 0 < s ^ α⁻¹ := Real.rpow_pos_of_pos hs _
  have h (v : Space) : ‖s ^ α⁻¹ • v‖ ^ α = s * ‖v‖ ^ α := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _), ← Real.rpow_mul hs.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have h3 : -(s ^ α⁻¹ • p.1) - s ^ α⁻¹ • p.2 = s ^ α⁻¹ • (-p.1 - p.2) := by rw [smul_sub, smul_neg]
  simp only [diagramIntegrand, Prod.smul_fst, Prod.smul_snd, h3, h]
  rw [show s * ‖p.1‖ ^ α * (s * ‖p.2‖ ^ α) * (s * ‖-p.1 - p.2‖ ^ α) = s ^ 3 * (‖p.1‖ ^ α * ‖p.2‖ ^ α * ‖-p.1 - p.2‖ ^ α) by ring, mul_div_assoc',
    mul_div_mul_left _ _ (by positivity)]
  congr 2
  ring

private theorem scaling {α s : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) (hs : 0 < s) :
    Integrable (diagramIntegrand α s) ∧ diagramIntegral α s = s ^ (3 - 6 / α) * diagramIntegral α 1 := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hc : 0 < s ^ α⁻¹ := Real.rpow_pos_of_pos hs _
  have hvol : (volume : Measure (Space × Space)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have he : diagramIntegrand α s = fun p => s ^ 3 * diagramIntegrand α 1 (s ^ α⁻¹ • p) := funext (integrand_scale hα0 hs)
  constructor
  · rw [he]
    exact ((integrable_one hα).comp_smul hc.ne').const_mul _
  · have hd : Module.finrank ℝ (Space × Space) = 6 := by simp [Module.finrank_prod]
    have hp : s ^ 3 * ((s ^ α⁻¹) ^ 6)⁻¹ = s ^ (3 - 6 / α) := by
      rw [← Real.rpow_natCast (s ^ α⁻¹), ← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le, ← Real.rpow_natCast s, ← Real.rpow_add hs]
      congr 1
      push_cast
      ring
    rw [diagramIntegral, he, integral_const_mul, Measure.integral_comp_smul, hd, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, hp, mul_div_assoc,
      diagramIntegral]

/-! ### The dependence on `α` -/

private theorem abs_integral_sub_le {α : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) :
    |(∫ p, diagramIntegrand α 1 p) - ∫ p, diagramIntegrand (3 / 2) 1 p| ≤ 150000000 * (∫ p, majorant p) * (α - 3 / 2) := by
  rw [← integral_sub (integrable_one hα) (integrable_one ⟨le_rfl, by norm_num⟩), ← integral_const_mul, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_majorant.const_mul _).mul_const _) ?_
  filter_upwards [ae_pos'] with p ⟨h1, h2, h3⟩
  rw [integrand_eq, integrand_eq, Real.norm_eq_abs, majorant]
  exact abs_prod_sub_le hα h1 h2 h3

/-! ### Small momenta -/

private theorem radial_le {α r : ℝ} (hα : α ∈ Icc (3 / 2 : ℝ) (8 / 5)) (hr : 0 < r) (hr1 : r ≤ 1) :
    r ^ (-α) * (r ^ (3 - 2 * α) * (1 + Real.posLog (1 / r))) ≤ 6 * r ^ (-2 : ℝ) := by
  have h1 : Real.posLog (1 / r) ≤ 5 * r ^ (-(1 / 5) : ℝ) := by
    have h := Real.log_le_rpow_div (inv_pos.2 hr).le (show (0 : ℝ) < 1 / 5 by norm_num)
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h
    rw [one_div]
    exact max_le (by positivity) (by linarith)
  have h2 : 1 ≤ r ^ (-(1 / 5) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num)
  calc _ ≤ r ^ (-α) * (r ^ (3 - 2 * α) * (6 * r ^ (-(1 / 5) : ℝ))) := by gcongr; linarith
    _ = 6 * (r ^ (-α) * r ^ (3 - 2 * α) * r ^ (-(1 / 5) : ℝ)) := by ring
    _ = 6 * r ^ (-α + (3 - 2 * α) + -(1 / 5)) := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    _ ≤ _ := by gcongr 6 * ?_; exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [hα.2])

private theorem ball_eq_profile (b : ℝ) (q : Space) :
    {q : Space | ‖q‖ ≤ b}.indicator (fun q => ENNReal.ofReal (‖q‖ ^ (-2 : ℝ))) q = GammaConstant.ballProfile b 2 ‖q‖ := by
  by_cases h : ‖q‖ ≤ b
  · rw [indicator_of_mem (show q ∈ {q : Space | ‖q‖ ≤ b} from h), GammaConstant.ballProfile, indicator_of_mem (mem_Iic.2 h)]
  · rw [indicator_of_notMem (show q ∉ {q : Space | ‖q‖ ≤ b} from h), GammaConstant.ballProfile, indicator_of_notMem (by simpa using h)]

private theorem measurableSet_ball (b : ℝ) : MeasurableSet {q : Space | ‖q‖ ≤ b} := measurableSet_le measurable_norm measurable_const

private theorem ball_integral {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun q : Space => ‖q‖ ^ (-2 : ℝ)) {q | ‖q‖ ≤ b} ∧ ∫ q : Space in {q | ‖q‖ ≤ b}, ‖q‖ ^ (-2 : ℝ) ≤ 4 * Real.pi * b := by
  have hm : Measurable fun q : Space => ‖q‖ ^ (-2 : ℝ) := by fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict {q : Space | ‖q‖ ≤ b}] fun q : Space => ‖q‖ ^ (-2 : ℝ) := .of_forall fun q => by positivity
  have h : ∫⁻ q : Space in {q | ‖q‖ ≤ b}, .ofReal (‖q‖ ^ (-2 : ℝ)) ≤ .ofReal (4 * Real.pi * b) := by
    rw [← lintegral_indicator (measurableSet_ball b)]
    simp only [ball_eq_profile]
    refine (GammaConstant.lintegral_ballProfile_le hb le_rfl).trans (le_of_eq ?_)
    norm_num
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

private theorem integrand_le_single {α : ℝ} (p q : Space) : diagramIntegrand α 1 (p, q) ≤ ‖p‖ ^ (-α) * singleIntegrand α p q := by
  have hn : ‖-p - q‖ = ‖p + q‖ := by rw [← neg_add', norm_neg]
  have he : Real.exp (-1 * (‖p‖ ^ α + ‖q‖ ^ α + ‖p + q‖ ^ α)) ≤ Real.exp (-‖q‖ ^ α) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ ‖p‖ ^ α := by positivity
    have h2 : 0 ≤ ‖p + q‖ ^ α := by positivity
    linarith
  simp only [diagramIntegrand, singleIntegrand, hn]
  calc _ ≤ Real.exp (-‖q‖ ^ α) / (‖p‖ ^ α * ‖q‖ ^ α * ‖p + q‖ ^ α) := by gcongr
    _ = _ := by rw [Real.rpow_neg (norm_nonneg _), mul_assoc, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private theorem small_momentum : ∃ C : ℝ, 0 ≤ C ∧ ∀ α ∈ Icc (3 / 2 : ℝ) (8 / 5), ∀ b ∈ Ioc (0 : ℝ) 1,
    ∫ p in {p : Space × Space | ‖p.1‖ ≤ b}, diagramIntegrand α 1 p ≤ C * b := by
  obtain ⟨C, hC⟩ := upperConstantSingle
  refine ⟨|C| * 6 * (4 * Real.pi), by positivity, fun α hα b hb => ?_⟩
  have hset : {p : Space × Space | ‖p.1‖ ≤ b} = {q : Space | ‖q‖ ≤ b} ×ˢ univ := by ext p; simp
  have hint := integrable_one hα
  have hball := ball_integral hb.1
  have hint' : Integrable (diagramIntegrand α 1) (volume.prod volume) := hint
  rw [hset, Measure.volume_eq_prod, setIntegral_prod _ hint'.integrableOn]
  simp only [Measure.restrict_univ]
  calc ∫ p in {q : Space | ‖q‖ ≤ b}, ∫ q, diagramIntegrand α 1 (p, q)
      ≤ ∫ p : Space in {q : Space | ‖q‖ ≤ b}, |C| * 6 * ‖p‖ ^ (-2 : ℝ) := by
        refine setIntegral_mono_ae_restrict hint'.integral_prod_left.integrableOn (hball.1.const_mul _) ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball b), ae_restrict_of_ae (Measure.ae_ne volume (0 : Space)),
          ae_restrict_of_ae hint'.prod_right_ae] with p hp hp0 hpi
        have hr : 0 < ‖p‖ := norm_pos_iff.2 hp0
        obtain ⟨h1, h2⟩ := hC α hα p hp0
        have hL : 0 ≤ Real.posLog (1 / ‖p‖) := Real.posLog_nonneg
        calc ∫ q, diagramIntegrand α 1 (p, q) ≤ ∫ q, ‖p‖ ^ (-α) * singleIntegrand α p q :=
              integral_mono hpi (h1.const_mul _) (integrand_le_single p)
          _ = ‖p‖ ^ (-α) * ∫ q, singleIntegrand α p q := integral_const_mul _ _
          _ ≤ ‖p‖ ^ (-α) * (|C| * ‖p‖ ^ (3 - 2 * α) * (1 + Real.posLog (1 / ‖p‖))) := by
              gcongr
              refine h2.trans ?_
              gcongr
              exact le_abs_self C
          _ = |C| * (‖p‖ ^ (-α) * (‖p‖ ^ (3 - 2 * α) * (1 + Real.posLog (1 / ‖p‖)))) := by ring
          _ ≤ |C| * (6 * ‖p‖ ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left (radial_le hα hr (le_trans hp hb.2)) (abs_nonneg C)
          _ = _ := by ring
    _ = |C| * 6 * ∫ p : Space in {q : Space | ‖q‖ ≤ b}, ‖p‖ ^ (-2 : ℝ) := integral_const_mul _ _
    _ ≤ |C| * 6 * (4 * Real.pi * b) := by gcongr; exact hball.2
    _ = _ := by ring

end LowerDiagram

open LowerDiagram

theorem diagramIntegral : Phi44Eps.DiagramIntegral.Stmt := by
  obtain ⟨C, hC0, hC⟩ := small_momentum
  have hM : 0 ≤ ∫ p, majorant p := integral_nonneg majorant_nonneg
  have hπ := Real.pi_pos
  set D := 150000000 * (∫ p, majorant p) / (2 * Real.pi) ^ 6 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C + D + 1, by positivity, fun ε hε hε1 => ?_⟩
  have hα := alpha_mem hε hε1
  refine ⟨fun s hs => scaling hα hs, ?_, fun b hb => (hC _ hα b hb).trans ?_⟩
  · have h1 : 9 * gammaTwo / (4 * Real.pi ^ 4) = Phi44Eps.diagramIntegral (3 / 2) 1 := by
      rw [gammaTwo_eq]; field_simp
    rw [h1, Phi44Eps.diagramIntegral, Phi44Eps.diagramIntegral, ← sub_div, abs_div, abs_of_pos (show 0 < (2 * Real.pi) ^ 6 by positivity)]
    calc _ ≤ 150000000 * (∫ p, majorant p) * (alphaExp ε - 3 / 2) / (2 * Real.pi) ^ 6 := by gcongr; exact abs_integral_sub_le hα
      _ = D * (ε / 2) := by rw [hD, alphaExp]; ring
      _ ≤ (C + D + 1) * ε := by nlinarith
  · have := hb.1
    gcongr
    linarith

end Phi44Eps.Proofs
