module

public import KPZ.Proofs.Foundations.Flow.Weak.UniformStep
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Weak.SmoothingInput
import KPZ.Proofs.Foundations.Flow.Weak.TimeLimit
import KPZ.Proofs.Foundations.Flow.Primitive
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import KPZ.Proofs.Foundations.Flow.Weak.Profile
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Cell

/-!
# Integrability over a space-time slab

Uniform smoothing controls the drift and the gradient term. Uniform increments and the
noise variance control the height after subtracting its value at the start of the slab.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

private theorem noise_step_first (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {q t : ℝ} (hqt : q ≤ t) (x : Plane) :
    let W := noiseField η d v ξ q t x
    Integrable W P ∧ (∫ ω, |W ω| ∂P) ≤ Real.sqrt ((t - q) * pairPotential η d v 0) := by
  dsimp only
  let k := pathProfile η d v l (Icc q t) (ContinuousMap.const ℝ x)
  have hL := Noise.memLp_eval hξ k
  have he : (∫ ω, ξ k ω ^ 2 ∂P) = (t - q) * pairPotential η d v 0 := by
    rw [← flowWeak_profile_norm_sq η hd hv hdl hqt (ContinuousMap.const ℝ x)]
    simpa only [k, pow_two, real_inner_self_eq_norm_mul_norm] using hξ.integral_mul k k
  refine ⟨hL.integrable (by norm_num), ?_⟩
  simpa only [noiseField, k, he] using flowWeak_integral_abs_le_sqrt hL

public theorem flowWeak_measurable_height_slab (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : Measurable (Function.uncurry ξ)) (s : ℝ) {h : Ω → Height} (hh : Measurable h) :
    Measurable (fun p : (ℝ × Plane) × Ω => flow η d v ξ s (max p.1.1 s) (h p.2) p.2) :=
  (flowWeak_measurable_clamped_flow (ξ := ξ) η hd hv hdl hξ s).comp
    ((measurable_fst.fst.prodMk (hh.comp measurable_snd)).prodMk measurable_snd)

private theorem measurable_height_eval {A : Type*} [MeasurableSpace A]
    {u : A → Height} {x : A → Plane} (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun a => u a (x a)) :=
  continuous_eval.measurable.comp (hu.prodMk hx)

/-- Almost surely the height, the drift, and the squared gradient are integrable
on every specified slab at positive time from the initial height. -/
public theorem flowWeak_slab_integrable (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt)
    {s r t : ℝ} (hsr : s < r) (_hrt : r ≤ t) {h : Height} (hp : IsPeriodic l h) :
    let Q := (volume.restrict (Icc r t)).prod (volume.restrict (cell l))
    let H (p : ℝ × Plane) (ω : Ω) := flow η d v ξ s p.1 h ω
    ∀ᵐ ω ∂P, Integrable (fun p => H p ω p.2) Q ∧
      Integrable (fun p => flowWeakDrift (pairPotential η d v 0) (H p ω, p.2)) Q ∧
      Integrable (fun p => ‖fderiv ℝ (H p ω) p.2‖ ^ 2) Q := by
  let T : Measure ℝ := volume.restrict (Icc r t)
  let X : Measure Plane := volume.restrict (cell l)
  let Q := T.prod X
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let : IsFiniteMeasure T := ⟨by
    dsimp only [T]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure X := KPZ.isFiniteMeasure_cell hl hlt
  let : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure (T.prod X))
  have htime : ∀ᵐ p ∂Q, p.1 ∈ Icc r t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  let H (p : (ℝ × Plane) × Ω) := flow η d v ξ s (max p.1.1 s) h p.2
  let H₀ (p : (ℝ × Plane) × Ω) := flow η d v ξ s r h p.2
  let a (p : (ℝ × Plane) × Ω) := H p p.1.2 - H₀ p p.1.2
  let b (p : (ℝ × Plane) × Ω) := flowWeakDrift (pairPotential η d v 0) (H p, p.1.2)
  let c (p : (ℝ × Plane) × Ω) := ‖fderiv ℝ (H p) p.1.2‖ ^ 2
  have hm := flowWeak_measurable_height_slab η hd hv hdl hξ.measurable_uncurry s
    (measurable_const (a := h) : Measurable (fun _ : Ω => h))
  have hm₀ : Measurable H₀ := by
    have harg : Measurable (fun p : (ℝ × Plane) × Ω => ((r, (0 : Plane)), p.2)) :=
      measurable_const.prodMk measurable_snd
    have hm' := hm.comp harg
    simpa only [H₀, Function.comp_def, max_eq_left hsr.le] using hm'
  have ha : Measurable a :=
    (measurable_height_eval hm measurable_fst.snd).sub (measurable_height_eval hm₀ measurable_fst.snd)
  have hb : Measurable b :=
    (flowWeak_measurable_drift _).comp (hm.prodMk measurable_fst.snd)
  have hc : Measurable c :=
    ((flowWeak_measurable_fderiv.comp (hm.prodMk measurable_fst.snd)).norm).pow_const 2
  obtain ⟨M, hM, hstep⟩ := flowWeak_uniform_step η hd hv hdl hlt hξ h1 h2 hsr hp
  have hB (p : ℝ × Plane) (hpr : r ≤ p.1) :
      Integrable (fun ω => b (p, ω)) P ∧ (∫ ω, |b (p, ω)| ∂P) ≤ Real.sqrt M := by
    obtain ⟨hL, h₂, _⟩ := hstep p.1 hpr p.2
    simpa only [b, H, max_eq_left (hsr.le.trans hpr)] using
      And.intro (hL.integrable (by norm_num))
        ((flowWeak_integral_abs_le_sqrt hL).trans (Real.sqrt_le_sqrt h₂))
  have hbi := flowWeak_integrable_prod_of_bound hb
    (htime.mono fun p hp' => (hB p hp'.1).1) (htime.mono fun p hp' => (hB p hp'.1).2)
  obtain ⟨B, _, hsmooth⟩ := flowWeak_smoothing_input η hd hv hdl hlt hξ h1 h2 hsr 1
  have hC (p : ℝ × Plane) (hpr : r ≤ p.1) :
      Integrable (fun ω => c (p, ω)) P ∧ (∫ ω, |c (p, ω)| ∂P) ≤ B 2 := by
    obtain ⟨A, _, hAi, hA⟩ := hsmooth p.1 hpr
    have hbound : ∀ᵐ ω ∂P, c (p, ω) ≤ Real.exp (2 * A ω) := by
      filter_upwards [hA] with ω hw
      have hh := (hw h hp).2.2.2 1 (by decide) (by decide) p.2
      rw [norm_iteratedFDeriv_one] at hh
      have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [pow_two (Real.exp _), ← Real.exp_add, ← two_mul] at hs
      simpa only [c, H, max_eq_left (hsr.le.trans hpr)] using hs
    have hi : Integrable (fun ω => c (p, ω)) P := (hAi 2).1.mono'
      (hc.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hbound.mono fun ω hw => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact_mod_cast hw)
    refine ⟨hi, ?_⟩
    have hnon (ω : Ω) : 0 ≤ c (p, ω) := sq_nonneg _
    simp only [abs_of_nonneg (hnon _)]
    exact (integral_mono_ae hi (hAi 2).1 (by exact_mod_cast hbound)).trans (hAi 2).2
  have hci := flowWeak_integrable_prod_of_bound hc
    (htime.mono fun p hp' => (hC p hp'.1).1) (htime.mono fun p hp' => (hC p hp'.1).2)
  obtain ⟨W, _, _, hW, _⟩ := noisePrimitive η d v l hd hv hdl hlt Ω P ξ hξ
  have hw₀ : 0 ≤ pairPotential η d v 0 := by
    have he := flowWeak_profile_norm_sq η hd hv hdl (s := 0) (t := 1) zero_le_one
      (ContinuousMap.const ℝ (0 : Plane))
    rw [sub_zero, one_mul] at he
    rw [← he]
    positivity
  have hA (p : ℝ × Plane) (hp' : p.1 ∈ Icc r t) :
      Integrable (fun ω => a (p, ω)) P ∧ (∫ ω, |a (p, ω)| ∂P) ≤
        Real.sqrt M * (t - r) + Real.sqrt ((t - r) * pairPotential η d v 0) := by
    let f (z : ℝ × Ω) := flow η d v ξ s z.1 h z.2 p.2 - ((W z.1 z.2) p.2 - (W s z.2) p.2)
    have hlong := flowWeak_long_increment (f := f) (M := Real.sqrt M) (r := r)
      (fun q τ hrq hτ hτ₁ => by
        have hqt := le_add_of_nonneg_right hτ.le (a := q)
        obtain ⟨hD, hD₂, _⟩ := (hstep q hrq p.2).2.2 τ hτ hτ₁
        have he : (fun ω => f (q + τ, ω) - f (q, ω)) =ᵐ[P]
            fun ω => flow η d v ξ s (q + τ) h ω p.2 - flow η d v ξ s q h ω p.2 -
              noiseField η d v ξ q (q + τ) p.2 ω := by
          filter_upwards [hW q (q + τ) hqt] with ω hw
          dsimp only [f]
          rw [← hw p.2]
          ring
        refine ⟨(hD.integrable (by norm_num)).congr he.symm, ?_⟩
        rw [integral_congr_ae (he.mono fun ω hw => congrArg abs hw)]
        exact ((flowWeak_integral_abs_le_sqrt hD).trans (Real.sqrt_le_sqrt hD₂)).trans_eq
          (by rw [Real.sqrt_mul hM, Real.sqrt_sq hτ.le])) hp'.1
    have hn := noise_step_first η hd hv hdl hξ.toIsWhiteNoise hp'.1 p.2
    let Δf ω := f (p.1, ω) - f (r, ω)
    let n ω := noiseField η d v ξ r p.1 p.2 ω
    have he : (fun ω => a (p, ω)) =ᵐ[P] fun ω => Δf ω + n ω := by
      filter_upwards [hW r p.1 hp'.1] with ω hw
      dsimp only [a, H, H₀, Δf, f, n]
      rw [max_eq_left (hsr.le.trans hp'.1), ← hw p.2]
      ring
    have hi : Integrable (fun ω => Δf ω + n ω) P := hlong.1.add hn.1
    refine ⟨hi.congr he.symm, ?_⟩
    rw [integral_congr_ae (he.mono fun ω hw => congrArg abs hw)]
    calc
      _ ≤ ∫ ω, |Δf ω| + |n ω| ∂P := integral_mono hi.abs (hlong.1.abs.add hn.1.abs)
        (fun ω => abs_add_le _ _)
      _ = _ + _ := integral_add hlong.1.abs hn.1.abs
      _ ≤ _ := add_le_add (hlong.2.trans (mul_le_mul_of_nonneg_left
          (sub_le_sub_right hp'.2 r) (Real.sqrt_nonneg _)))
        (hn.2.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (sub_le_sub_right hp'.2 r) hw₀)))
  have hai := flowWeak_integrable_prod_of_bound ha
    (htime.mono fun p hp' => (hA p hp').1) (htime.mono fun p hp' => (hA p hp').2)
  filter_upwards [hai.prod_left_ae, hbi.prod_left_ae, hci.prod_left_ae] with ω haω hbω hcω
  have hbase : Integrable (fun p : ℝ × Plane => H₀ (p, ω) p.2) Q := by
    have hsp : Integrable (fun x => flow η d v ξ s r h ω x) X :=
      ((flow η d v ξ s r h ω).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Plane) l.toReal)).mono_set (KPZ.cell_subset_ball hl hlt)
    simpa only [one_mul] using (integrable_const (μ := T) (1 : ℝ)).mul_prod hsp
  refine ⟨(haω.add hbase).congr ?_, hbω.congr ?_, hcω.congr ?_⟩ <;>
    filter_upwards [htime] with p hp' <;>
    simp only [a, b, c, H, H₀, Pi.add_apply, max_eq_left (hsr.le.trans hp'.1), sub_add_cancel]

end KPZ.Foundations
