module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From short differences to an integrated time equation

Integrating a forward difference telescopes to the difference of two short
endpoint averages. This uses the drift at every time in the interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A second-moment bound implies the corresponding absolute first-moment bound. -/
public theorem flowWeak_integral_abs_le_sqrt {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, |f ω| ∂P) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have hi := hf.integrable (by norm_num)
  have hs := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hs' : Integrable (fun ω => |f ω| ^ 2) P := by simpa only [sq_abs] using hs
  have h := ((show Even 2 by exact ⟨1, rfl⟩).convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_id.pow 2).continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hi.abs hs'
  apply Real.le_sqrt_of_sq_le
  simpa only [Function.comp_def, sq_abs] using h

/-- A uniformly bounded absolute first moment for sections yields product integrability
on a finite measure space. -/
public theorem flowWeak_integrable_prod_of_bound {A : Type*} [MeasurableSpace A]
    {Q : Measure A} [IsFiniteMeasure Q] {g : A × Ω → ℝ}
    (hm : Measurable g) {B : ℝ} (hi : ∀ᵐ a ∂Q, Integrable (fun ω => g (a, ω)) P)
    (hb : ∀ᵐ a ∂Q, (∫ ω, |g (a, ω)| ∂P) ≤ B) :
    Integrable g (Q.prod P) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨hi, ?_⟩
  refine Integrable.of_bound ((hm.norm.stronglyMeasurable.integral_prod_right'
    (ν := P)).aestronglyMeasurable) B ?_
  filter_upwards [hb] with a ha
  change ‖∫ ω, ‖g (a, ω)‖ ∂P‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simpa only [Real.norm_eq_abs] using ha

omit [IsProbabilityMeasure P] in
/-- Chain a bound for short increments over an interval of arbitrary finite length. -/
public theorem flowWeak_long_increment {f : ℝ × Ω → ℝ} {r : ℝ} {M : ℝ}
    (hstep : ∀ (q τ : ℝ), r ≤ q → 0 < τ → τ ≤ 1 →
      Integrable (fun ω => f (q + τ, ω) - f (q, ω)) P ∧
        (∫ ω, |f (q + τ, ω) - f (q, ω)| ∂P) ≤ M * τ)
    {t : ℝ} (hrt : r ≤ t) :
    Integrable (fun ω => f (t, ω) - f (r, ω)) P ∧
      (∫ ω, |f (t, ω) - f (r, ω)| ∂P) ≤ M * (t - r) := by
  rcases hrt.eq_or_lt with rfl | hrt
  · simp
  obtain ⟨n, hn⟩ := exists_nat_gt (t - r)
  have hn₀ : (0 : ℝ) < n := (sub_pos.mpr hrt).trans hn
  let δ := (t - r) / n
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrt) hn₀
  have hδ₁ : δ ≤ 1 := (div_le_one hn₀).2 hn.le
  let a (i : ℕ) := r + i * δ
  have hnext (i : ℕ) : a (i + 1) = a i + δ := by dsimp only [a]; push_cast; ring
  have ha (i : ℕ) : r ≤ a i := le_add_of_nonneg_right (by positivity)
  have hind (i : ℕ) : Integrable (fun ω => f (a i, ω) - f (r, ω)) P ∧
      (∫ ω, |f (a i, ω) - f (r, ω)| ∂P) ≤ M * (i * δ) := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have h := hstep (a i) δ (ha i) hδ hδ₁
      rw [hnext]
      have he (ω : Ω) : f (a i + δ, ω) - f (r, ω) =
          (f (a i + δ, ω) - f (a i, ω)) + (f (a i, ω) - f (r, ω)) := by ring
      have hi := h.1.add ih.1
      refine ⟨hi.congr (Eventually.of_forall fun ω => (he ω).symm), ?_⟩
      simp only [he]
      refine (integral_mono hi.abs (h.1.abs.add ih.1.abs) (fun ω => abs_add_le _ _)).trans ?_
      simp only [Pi.add_apply, integral_add h.1.abs ih.1.abs, Nat.cast_succ, add_mul, one_mul]
      linarith only [h.2, ih.2]
  have hnδ : (n : ℝ) * δ = t - r := by dsimp only [δ]; field_simp
  have han : a n = t := by dsimp only [a]; rw [hnδ]; ring
  simpa only [han, hnδ] using hind n

private theorem finite_time_telescope {f b : ℝ → ℝ} {r t τ : ℝ}
    (hrt : r ≤ t) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hf : IntervalIntegrable f volume r (t + 1)) (hb : IntervalIntegrable b volume r t) :
    (∫ q in r..t, (f (q + τ) - f q - τ * b q)) / τ =
      (∫ q in t..t + τ, f q - f t) / τ - (∫ q in r..r + τ, f q - f r) / τ +
        (f t - f r - ∫ q in r..t, b q) := by
  have hrτ : r ≤ r + τ := le_add_of_nonneg_right hτ.le
  have htτ : t ≤ t + τ := le_add_of_nonneg_right hτ.le
  have hrtτ : r + τ ≤ t + τ := by linarith only [hrt]
  have ht₁ : t + τ ≤ t + 1 := by linarith only [hτ₁]
  have hsub {a b : ℝ} (hra : r ≤ a) (hab : a ≤ b) (hbt : b ≤ t + 1) :
      IntervalIntegrable f volume a b := by
    refine hf.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le (hrt.trans (le_add_of_nonneg_right zero_le_one))]
    exact Icc_subset_Icc hra hbt
  have hi := hsub le_rfl hrt (le_add_of_nonneg_right zero_le_one)
  have his := hsub hrτ hrtτ ht₁
  have hsl : IntervalIntegrable (fun q => f (q + τ)) volume r t := by
    simpa only [add_sub_cancel_right] using his.comp_add_right τ
  have hie := hsub hrt htτ ht₁
  have hib := hsub le_rfl hrτ (hrtτ.trans ht₁)
  have htel := intervalIntegral.integral_interval_sub_interval_comm' his hi hib.symm
  rw [intervalIntegral.integral_sub (hsl.sub hi) (hb.const_mul τ),
    intervalIntegral.integral_sub hsl hi, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hie (intervalIntegrable_const (c := f t)),
    intervalIntegral.integral_sub hib (intervalIntegrable_const (c := f r)),
    intervalIntegral.integral_const, intervalIntegral.integral_const, htel]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem right_average_bound {f : ℝ × Ω → ℝ} (hm : Measurable f) {u τ M : ℝ}
    (hτ : 0 < τ) (hM : 0 ≤ M)
    (hinc : ∀ q ∈ Icc u (u + τ),
      Integrable (fun ω => f (q, ω) - f (u, ω)) P ∧
        (∫ ω, |f (q, ω) - f (u, ω)| ∂P) ≤ M * (q - u)) :
    let V := fun ω => (∫ q in u..u + τ, f (q, ω) - f (u, ω)) / τ
    Integrable V P ∧ (∫ ω, |V ω| ∂P) ≤ M * τ := by
  dsimp only
  let Q : Measure ℝ := volume.restrict (Icc u (u + τ))
  let : IsFiniteMeasure Q := ⟨by
    simp only [Q, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let d (p : ℝ × Ω) := f p - f (u, p.2)
  have hd : Measurable d := hm.sub (hm.comp (measurable_const.prodMk measurable_snd))
  have hQ : ∀ᵐ q ∂Q, q ∈ Icc u (u + τ) := ae_restrict_mem measurableSet_Icc
  have hi : Integrable d (Q.prod P) :=
    flowWeak_integrable_prod_of_bound hd (B := M * τ) (hQ.mono fun q hq => (hinc q hq).1)
      (hQ.mono fun q hq => ((hinc q hq).2).trans (mul_le_mul_of_nonneg_left
        (by linarith only [hq.2]) hM))
  have hτ' : u ≤ u + τ := le_add_of_nonneg_right hτ.le
  simp_rw [intervalIntegral.integral_of_le hτ', ← integral_Icc_eq_integral_Ioc]
  change Integrable (fun ω => (∫ q, d (q, ω) ∂Q) / τ) P ∧
    (∫ ω, |(∫ q, d (q, ω) ∂Q) / τ| ∂P) ≤ _
  refine ⟨hi.integral_prod_right.div_const τ, ?_⟩
  have hQmass : Q.real univ = τ := by
    change ((volume.restrict (Icc u (u + τ))) univ).toReal = _
    rw [Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal hτ.le]
  have h := calc
      (∫ ω, |∫ q, d (q, ω) ∂Q| ∂P) ≤ ∫ ω, ∫ q, |d (q, ω)| ∂Q ∂P :=
        integral_mono hi.integral_prod_right.abs hi.abs.integral_prod_right fun ω =>
          abs_integral_le_integral_abs
      _ = ∫ q, ∫ ω, |d (q, ω)| ∂P ∂Q := by
        exact (integral_integral_swap (f := fun q ω => |d (q, ω)|) hi.abs).symm
      _ ≤ ∫ _ : ℝ, M * τ ∂Q := by
        refine integral_mono_ae hi.abs.integral_prod_left (integrable_const _) ?_
        filter_upwards [hQ] with q hq
        exact ((hinc q hq).2).trans (mul_le_mul_of_nonneg_left (by linarith only [hq.2]) hM)
      _ = M * τ * τ := by rw [integral_const, hQmass, smul_eq_mul]; ring
  simp_rw [abs_div, abs_of_pos hτ, integral_div]
  exact (div_le_iff₀ hτ).2 h

/-- Integrated time equation from quantitative short increments and a vanishing averaged
error. The drift enters at its actual time, so no time continuity of the drift is needed. -/
public theorem flowWeak_time_limit {f b : ℝ × Ω → ℝ} (hm : Measurable f)
    {r t : ℝ} (hrt : r ≤ t) {M A : ℝ} (hM : 0 ≤ M)
    (hfi : Integrable f ((volume.restrict (Icc r (t + 1))).prod P))
    (hbi : Integrable b ((volume.restrict (Icc r t)).prod P))
    (hinc : ∀ (q τ : ℝ), r ≤ q → 0 < τ → τ ≤ 1 →
      Integrable (fun ω => f (q + τ, ω) - f (q, ω)) P ∧
        (∫ ω, |f (q + τ, ω) - f (q, ω)| ∂P) ≤ M * τ)
    (herr : ∀ τ, 0 < τ → τ ≤ 1 →
      let E := fun ω => (∫ q in r..t, f (q + τ, ω) - f (q, ω) - τ * b (q, ω)) / τ
      Integrable E P ∧ (∫ ω, |E ω| ∂P) ≤ A * τ ^ (1 / 4 : ℝ)) :
    ∀ᵐ ω ∂P, f (t, ω) - f (r, ω) = ∫ q in r..t, b (q, ω) := by
  let R := fun ω => f (t, ω) - f (r, ω) - ∫ q in r..t, b (q, ω)
  have hR : Integrable R P := by
    simp_rw [R, intervalIntegral.integral_of_le hrt, ← integral_Icc_eq_integral_Ioc]
    exact (flowWeak_long_increment hinc hrt).1.sub hbi.integral_prod_right
  have hn : 0 ≤ ∫ ω, |R ω| ∂P := integral_nonneg (fun _ => abs_nonneg _)
  have hε (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
      (∫ ω, |R ω| ∂P) ≤ A * τ ^ (1 / 4 : ℝ) + 2 * M * τ := by
    let V (u : ℝ) (ω : Ω) := (∫ q in u..u + τ, f (q, ω) - f (u, ω)) / τ
    let E := fun ω => (∫ q in r..t, f (q + τ, ω) - f (q, ω) - τ * b (q, ω)) / τ
    have hV (u : ℝ) (hru : r ≤ u) : Integrable (V u) P ∧ (∫ ω, |V u ω| ∂P) ≤ M * τ := by
      apply right_average_bound hm hτ hM
      intro q hq
      rcases hq.1.eq_or_lt with he | he
      · subst q
        simp
      · have hb := hinc u (q - u) hru (sub_pos.mpr he) (by linarith only [hq.2, hτ₁])
        simpa only [add_sub_cancel] using hb
    obtain ⟨hEi, hE⟩ := herr τ hτ hτ₁
    have he : R =ᵐ[P] fun ω => E ω - V t ω + V r ω := by
      filter_upwards [hfi.prod_left_ae, hbi.prod_left_ae] with ω hf' hb'
      have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le
        (hrt.trans (le_add_of_nonneg_right zero_le_one))).2 hf'
      have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le hrt).2 hb'
      have h := finite_time_telescope hrt hτ hτ₁ hi hj
      change E ω = V t ω - V r ω + R ω at h
      linarith only [h]
    have hnorm : (fun ω => |R ω|) =ᵐ[P] fun ω => |E ω - V t ω + V r ω| :=
      he.mono fun _ he' => congrArg abs he'
    rw [integral_congr_ae hnorm]
    calc
      _ ≤ ∫ ω, (|E ω| + |V t ω|) + |V r ω| ∂P := by
        refine integral_mono ((hEi.sub (hV t hrt).1).add (hV r le_rfl).1).abs
          ((hEi.abs.add (hV t hrt).1.abs).add (hV r le_rfl).1.abs) ?_
        intro ω
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (E ω) (-V t ω)
      _ ≤ _ := by
        have hI₁ := integral_add hEi.abs (hV t hrt).1.abs
        have hI₂ := integral_add (hEi.abs.add (hV t hrt).1.abs) (hV r le_rfl).1.abs
        simp only [Pi.add_apply] at hI₂
        change (∫ ω, |E ω| + |V t ω| + |V r ω| ∂P) ≤ _
        change (∫ ω, |E ω| + |V t ω| + |V r ω| ∂P) =
          (∫ ω, |E ω| + |V t ω| ∂P) + ∫ ω, |V r ω| ∂P at hI₂
        rw [hI₂, hI₁]
        linarith only [hE, (hV t hrt).2, (hV r le_rfl).2]
  have hlim : Tendsto (fun τ : ℝ => A * τ ^ (1 / 4 : ℝ) + 2 * M * τ) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ => A * τ ^ (1 / 4 : ℝ) + 2 * M * τ) 0 :=
      (continuous_const.continuousAt.mul (Real.continuousAt_rpow_const 0 (1 / 4)
        (Or.inr (by norm_num)))).add
        (continuous_const.continuousAt.mul continuous_id.continuousAt)
    simpa only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero, add_zero] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hz : (∫ ω, |R ω| ∂P) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    have hnear : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < 1 :=
      Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      hnear.filter_mono nhdsWithin_le_nhds] with τ hτ hτ₁
    exact hε τ hτ hτ₁.le
  have hR₀ := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hR.abs).mp
    (le_antisymm hz hn)
  filter_upwards [hR₀] with ω hω
  exact sub_eq_zero.mp (abs_eq_zero.mp hω)

end KPZ.Foundations
