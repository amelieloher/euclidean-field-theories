module

public import Phi44.Defs.P1.LatticeOps
import Phi44.Proofs.P1.OU.SummableTestLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# From a sitewise coupling to characteristic functions of tested fields

Uniform second moments and local `L²` convergence suffice for the
summable spatial tests in the torus reduction at paper line 4948.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem ou_eLpNorm_two_eq {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P = (∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P) ^ ((2 : ℝ)⁻¹) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    ENNReal.toReal_ofNat, one_div]
  congr 1
  exact lintegral_congr fun _ => ENNReal.rpow_two _

private theorem ou_integral_abs_le_second {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    {C : ℝ≥0∞} (hC : C < ⊤) (hb : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P ≤ C) :
    Integrable f P ∧ (∫ ω, |f ω| ∂P) ≤ (C ^ ((2 : ℝ)⁻¹)).toReal := by
  have he : eLpNorm f 2 P ≤ C ^ ((2 : ℝ)⁻¹) := by
    rw [ou_eLpNorm_two_eq hf]
    exact ENNReal.rpow_le_rpow hb (by positivity)
  have ht := ENNReal.rpow_lt_top_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹) hC.ne
  have h₁ := (eLpNorm_le_eLpNorm_of_exponent_le (f := f) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans he
  have hMem : MemLp f 1 P := memLp_iff.mpr (h₁.trans_lt ht)
  refine ⟨memLp_one_iff_integrable.mp hMem, ?_⟩
  have hh := ENNReal.toReal_mono ht.ne h₁
  rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hf] at hh
  simpa only [Real.norm_eq_abs] using hh

/-- Sitewise convergence in second moment implies convergence of the
characteristic function of every summably weighted linear test. -/
public theorem ou_weighted_marginal_charFun_limit
    (X : ℕ → ι → Ω → ℝ) (Y : ι → Ω → ℝ)
    (hX : ∀ M i, AEStronglyMeasurable (X M i) P) (hY : ∀ i, AEStronglyMeasurable (Y i) P)
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hXB : ∀ M i, (∫⁻ ω, ‖X M i ω‖ₑ ^ 2 ∂P) ≤ C)
    (hYB : ∀ i, (∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂P) ≤ C)
    (hLim : ∀ i, Tendsto (fun M => ∫⁻ ω, ‖X M i ω - Y i ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    (a : ι → ℝ) (ha : Summable (fun i => |a i|)) :
    Tendsto (fun M => ∫ ω, Complex.exp (((∑' i, a i * X M i ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (((∑' i, a i * Y i ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  have hiX (M i) := ou_integral_abs_le_second (hX M i) hC (hXB M i)
  have hiY (i) := ou_integral_abs_le_second (hY i) hC (hYB i)
  have hLim₁ (i : ι) : Tendsto (fun M => ∫ ω, |X M i ω - Y i ω| ∂P) atTop (𝓝 0) := by
    let B := fun M => ∫⁻ ω, ‖X M i ω - Y i ω‖ₑ ^ 2 ∂P
    have hBt : Tendsto (fun M => (B M ^ ((2 : ℝ)⁻¹)).toReal) atTop (𝓝 0) := by
      have hcont : Continuous fun x : ℝ≥0∞ => x ^ ((2 : ℝ)⁻¹) := ENNReal.continuous_rpow_const
      have hh := hcont.continuousAt.tendsto.comp (hLim i)
      have hh' : Tendsto (fun M => B M ^ ((2 : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : 0 < (2 : ℝ)⁻¹)] using hh
      simpa only [ENNReal.toReal_zero, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh'
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _ hBt
    filter_upwards [(hLim i).eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))]
      with M hM
    exact (ou_integral_abs_le_second ((hX M i).sub (hY i)) hM le_rfl).2
  have hTest := ou_summable_test_L1_limit a ha X Y (fun M i => (hiX M i).1) (fun i => (hiY i).1)
    _ (fun M i => (hiX M i).2) (fun i => (hiY i).2) hLim₁
  let U := fun M ω => ∑' i, a i * X M i ω
  let V := fun ω => ∑' i, a i * Y i ω
  let e := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
  have hLip (x y : ℝ) : ‖e x - e y‖ ≤ |x - y| := by
    have he : e x - e y = e y * (Complex.exp (Complex.I * (↑(x - y) : ℂ)) - 1) := by
      unfold e
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hi (W : Ω → ℝ) (hW : AEStronglyMeasurable W P) : Integrable (e ∘ W) P := by
    apply (integrable_const (1 : ℝ)).mono'
      ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).comp_aestronglyMeasurable hW)
    exact Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le
  have hU (M : ℕ) : AEStronglyMeasurable (U M) P :=
    AEStronglyMeasurable.tsum fun i => (hX M i).const_mul _
  have hV : AEStronglyMeasurable V P := AEStronglyMeasurable.tsum fun i => (hY i).const_mul _
  change Tendsto (fun M => ∫ ω, e (U M ω) ∂P) atTop (𝓝 (∫ ω, e (V ω) ∂P))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hTest
  have hD (M : ℕ) : Integrable (fun ω => |U M ω - V ω|) P := by
    have hVintegrable := ou_summable_test_integrable a ha Y (fun i => (hiY i).1) _ (fun i => (hiY i).2)
    have hUintegrable := ou_summable_test_integrable a ha (X M) (fun i => (hiX M i).1) _ (fun i => (hiX M i).2)
    exact (hUintegrable.sub hVintegrable).abs
  have hiU : Integrable (fun ω => e (U M ω)) P := hi (U M) (hU M)
  have hiV : Integrable (fun ω => e (V ω)) P := hi V hV
  rw [← integral_sub hiU hiV]
  exact norm_integral_le_of_norm_le (hD M) (Eventually.of_forall fun ω => hLip (U M ω) (V ω))

end Phi44.Proofs
