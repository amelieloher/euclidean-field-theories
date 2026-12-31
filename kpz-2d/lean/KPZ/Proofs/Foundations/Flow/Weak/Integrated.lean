module

public import KPZ.Proofs.Foundations.Flow.Weak.AverageErrors
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import KPZ.Proofs.Foundations.Flow.Weak.TimeLimit
import KPZ.Proofs.Foundations.Flow.Weak.UniformStep

/-!
# Integrated equation for the noise-corrected flow

At each fixed spatial point, the short-step error average tends to zero.
The noise-corrected flow therefore has an absolutely continuous time
representative on intervals bounded away from the initial time.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

private theorem normalized_error_bound {G : Ω → ℝ} (hmG : Measurable G) {τ M T : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hi : Integrable (fun ω => G ω ^ 2) P)
    (hb : (∫ ω, G ω ^ 2 ∂P) ≤
      (M * τ * τ ^ (3 / 2 : ℝ)) * T ^ 2 + (M * τ ^ 2) * (T * (2 * τ))) :
    Integrable (fun ω => G ω / τ) P ∧
      (∫ ω, |G ω / τ| ∂P) ≤ Real.sqrt (M * T ^ 2 + 2 * M * T) * τ ^ (1 / 4 : ℝ) := by
  let L := fun ω => G ω / τ
  let C := M * T ^ 2 + 2 * M * T
  have hc : 0 ≤ C := by dsimp only [C]; positivity
  have hL₂ : Integrable (fun ω => L ω ^ 2) P := by
    simpa only [L, div_pow] using hi.div_const (τ ^ 2)
  have hLp := (memLp_two_iff_integrable_sq (hmG.div_const τ).aestronglyMeasurable).2 hL₂
  have hpow : τ ^ (3 / 2 : ℝ) = τ * Real.sqrt τ := by
    calc
      _ = τ ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_add hτ, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsmall : τ ≤ Real.sqrt τ := by
    exact Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left hτ₁ hτ.le])
  have hLI : (∫ ω, L ω ^ 2 ∂P) ≤ C * Real.sqrt τ := by
    simp only [L, div_pow, integral_div]
    refine (div_le_iff₀ (sq_pos_of_pos hτ)).2 (hb.trans ?_)
    rw [hpow]
    have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2 * M * T * τ ^ 2 by positivity)
    dsimp only [C]
    nlinarith only [h]
  refine ⟨hLp.integrable (by norm_num), (flowWeak_integral_abs_le_sqrt hLp).trans ?_⟩
  refine (Real.sqrt_le_sqrt hLI).trans_eq ?_
  rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow (Real.sqrt τ), Real.sqrt_eq_rpow τ,
    ← Real.rpow_mul hτ.le]
  congr 1
  norm_num

/-- At each fixed point, the noise-corrected height evolves by the time integral of the drift. -/
public theorem flowWeak_integrated_corrected (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt)
    {s r t : ℝ} (hsr : s < r) (hrt : r ≤ t) {h : Height} (hp : IsPeriodic l h)
    (x : Plane) :
    let f := flowWeakCorrected η d v ξ s h x
    let b := flowWeakDriftAt η d v ξ s h x
    ∀ᵐ ω ∂P, IntervalIntegrable (fun q => b (q, ω)) volume r t ∧
      f (t, ω) - f (r, ω) = ∫ q in r..t, b (q, ω) := by
  dsimp only
  let f := flowWeakCorrected η d v ξ s h x
  let b := flowWeakDriftAt η d v ξ s h x
  let f₀ (p : ℝ × Ω) := f p - f (r, p.2)
  have hf := flowWeak_measurable_corrected η hd hv hdl hξ.measurable_uncurry s h x
  have hb := flowWeak_measurable_driftAt η hd hv hdl hξ.measurable_uncurry s h x
  have hf₀ : Measurable f₀ := hf.sub (hf.comp (measurable_const.prodMk measurable_snd))
  obtain ⟨M, hM, hshort, havg⟩ := flowWeak_average_errors η hd hv hdl hlt hξ h1 h2 hsr hp
  obtain ⟨C, hC, hstep⟩ := flowWeak_uniform_step η hd hv hdl hlt hξ h1 h2 hsr hp
  have hinc (q τ : ℝ) (hrq : r ≤ q) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
      Integrable (fun ω => f₀ (q + τ, ω) - f₀ (q, ω)) P ∧
        (∫ ω, |f₀ (q + τ, ω) - f₀ (q, ω)| ∂P) ≤ Real.sqrt M * τ := by
    obtain ⟨hLp, hsq⟩ := hshort x q hrq τ hτ hτ₁
    have he (ω : Ω) : f₀ (q + τ, ω) - f₀ (q, ω) = f (q + τ, ω) - f (q, ω) := by
      dsimp only [f₀]
      ring
    simp only [he]
    refine ⟨hLp.integrable (by norm_num), (flowWeak_integral_abs_le_sqrt hLp).trans ?_⟩
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul hM, Real.sqrt_sq hτ.le])
  let Q : Measure ℝ := volume.restrict (Icc r (t + 1))
  let Q' : Measure ℝ := volume.restrict (Icc r t)
  let : IsFiniteMeasure Q := ⟨by
    simp only [Q, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure Q' := ⟨by
    simp only [Q', Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hQ : ∀ᵐ q ∂Q, q ∈ Icc r (t + 1) := ae_restrict_mem measurableSet_Icc
  have hQ' : ∀ᵐ q ∂Q', q ∈ Icc r t := ae_restrict_mem measurableSet_Icc
  have hlong (q : ℝ) (hq : r ≤ q) : Integrable (fun ω => f₀ (q, ω)) P ∧
      (∫ ω, |f₀ (q, ω)| ∂P) ≤ Real.sqrt M * (q - r) := by
    simpa only [f₀, sub_self, sub_zero] using flowWeak_long_increment hinc hq
  have hfi : Integrable f₀ (Q.prod P) :=
    flowWeak_integrable_prod_of_bound hf₀ (B := Real.sqrt M * (t + 1 - r))
      (hQ.mono fun q hq => (hlong q hq.1).1) (hQ.mono fun q hq =>
        ((hlong q hq.1).2).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hq.2 r)
          (Real.sqrt_nonneg _)))
  have hbLp (q : ℝ) (hq : r ≤ q) : MemLp (fun ω => b (q, ω)) 2 P ∧
      (∫ ω, b (q, ω) ^ 2 ∂P) ≤ C := by
    simpa only [b, flowWeakDriftAt, max_eq_left (hsr.le.trans hq)] using
      And.intro (hstep q hq x).1 (hstep q hq x).2.1
  have hbi : Integrable b (Q'.prod P) :=
    flowWeak_integrable_prod_of_bound hb (B := Real.sqrt C)
      (hQ'.mono fun q hq => (hbLp q hq.1).1.integrable (by norm_num))
      (hQ'.mono fun q hq => (flowWeak_integral_abs_le_sqrt (hbLp q hq.1).1).trans
        (Real.sqrt_le_sqrt (hbLp q hq.1).2))
  have herr (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
      let E := fun ω => (∫ q in r..t, f₀ (q + τ, ω) - f₀ (q, ω) - τ * b (q, ω)) / τ
      Integrable E P ∧ (∫ ω, |E ω| ∂P) ≤
        Real.sqrt (M * (t - r) ^ 2 + 2 * M * (t - r)) * τ ^ (1 / 4 : ℝ) := by
    dsimp only
    let E := fun p : ℝ × Ω => f (p.1 + τ, p.2) - f p - τ * b p
    have hEm : Measurable E :=
      ((hf.comp ((measurable_fst.add_const τ).prodMk measurable_snd)).sub hf).sub (hb.const_mul τ)
    have hGm : Measurable (fun ω => ∫ q, E (q, ω) ∂Q') :=
      (hEm.stronglyMeasurable.integral_prod_left' (μ := Q')).measurable
    have he (q : ℝ) (ω : Ω) : f₀ (q + τ, ω) - f₀ (q, ω) - τ * b (q, ω) = E (q, ω) := by
      dsimp only [E, f₀]
      ring
    simp_rw [he, intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc]
    exact normalized_error_bound hGm hτ hτ₁ hM (sub_nonneg.mpr hrt)
      (havg x t hrt τ hτ hτ₁).1 (havg x t hrt τ hτ hτ₁).2
  have he := flowWeak_time_limit hf₀ hrt (Real.sqrt_nonneg M) hfi hbi hinc herr
  filter_upwards [hbi.prod_left_ae, he] with ω hbω heω
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hrt).2 hbω, ?_⟩
  have he' : f₀ (t, ω) - f₀ (r, ω) = f (t, ω) - f (r, ω) := by
    dsimp only [f₀]
    ring
  exact he'.symm.trans heω

end KPZ.Foundations
