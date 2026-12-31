module

public import KPZ.Statements.SHF.Stationary
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The ratio of Corollary 3.3(ii) in terms of the measures

`04-stationary.tex:142`: "the ratio `Ξ = ν^{(k)}_t(g)/Γ^{(k)}_ς`, in which the normalisation
`e^{-F_1(H_0,0)}` cancels". The numerator `∫ e^{H_t} g` and the denominator
`∫∫∫ e^{H_s(x)} p_ς(x' - x) 𝒵_{s+ς,t}(x', y) g(y)` of Corollary 3.3(ii) are `e^{F}` times
`ν_t(g)` and `(ν_s •_ς 𝒵_{s+ς,t})(g)` (Tonelli); both are measurable in the sample point.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

theorem measurable_heat' (ς : ℝ) :
    Measurable fun p : Plane × Plane => ENNReal.ofReal (heatKernel ς (p.1 - p.2)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold heatKernel
  fun_prop

theorem measurable_heat_left (ς : ℝ) (a : Plane) :
    Measurable fun x : Plane => ENNReal.ofReal (heatKernel ς (a - x)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold heatKernel
  fun_prop

theorem measurable_heat_three (ς : ℝ) :
    Measurable fun q : (Plane × Plane) × Plane => ENNReal.ofReal (heatKernel ς (q.1.1 - q.2)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold heatKernel
  fun_prop

theorem measurable_heat_three' (ς : ℝ) :
    Measurable fun q : (Plane × Plane) × Plane =>
      ENNReal.ofReal (heatKernel ς (q.2 - q.1.2)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold heatKernel
  fun_prop

/-- **Tonelli for the junction.** For a measure `c e(x) dx`, a kernel `K(x', y) dx' dy` and
`G ≥ 0`, `(c e dx •_ς K)(G) = c ∫ (∫∫ e(x) p_ς(x' - x) K(x', y) dx' dx) G(y) dy`. -/
public theorem lintegral_heatJoin_withDensity {e : Plane → ℝ≥0∞} (he : Measurable e) (c : ℝ≥0∞)
    {K : Plane × Plane → ℝ≥0∞} (hK : Measurable K) {G : Plane → ℝ≥0∞} (hG : Measurable G)
    (ς : ℝ) :
    ∫⁻ y, G y ∂(heatJoin (volume.withDensity fun x => c * e x) ς (volume.withDensity K)) =
      c * ∫⁻ y, (∫⁻ x, ∫⁻ x', e x * ENNReal.ofReal (heatKernel ς (x' - x)) * K (x', y)) *
        G y := by
  set w : Plane × Plane → ℝ≥0∞ := fun z =>
    ∫⁻ x, ENNReal.ofReal (heatKernel ς (z.1 - x)) ∂(volume.withDensity fun x => c * e x)
  have hp := measurable_heat' ς
  have hw' : ∀ z, w z = c * ∫⁻ x, e x * ENNReal.ofReal (heatKernel ς (z.1 - x)) := by
    intro z
    have hpz := measurable_heat_left ς z.1
    simp only [w]
    rw [lintegral_withDensity_eq_lintegral_mul _ (f := fun x => c * e x)
      (measurable_const.mul he) hpz,
      ← lintegral_const_mul _ (f := fun x => e x * ENNReal.ofReal (heatKernel ς (z.1 - x)))
        (he.mul hpz)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    ring
  have hw : Measurable w := by
    have h1 : Measurable fun q : (Plane × Plane) × Plane =>
        e q.2 * ENNReal.ofReal (heatKernel ς (q.1.1 - q.2)) :=
      (he.comp measurable_snd).mul (measurable_heat_three ς)
    have h2 := Measurable.lintegral_prod_right' (ν := (volume : Measure Plane))
      (f := fun q : (Plane × Plane) × Plane => e q.2 * ENNReal.ofReal (heatKernel ς (q.1.1 - q.2)))
      h1
    have e1 : w = fun z => c * ∫⁻ x, e x * ENNReal.ofReal (heatKernel ς (z.1 - x)) := funext hw'
    rw [e1]
    exact h2.const_mul c
  have hG2 : Measurable fun z : Plane × Plane => G z.2 := hG.comp measurable_snd
  -- the integrand of the inner integral, jointly measurable
  have hF : ∀ y, Measurable fun q : Plane × Plane =>
      e q.2 * ENNReal.ofReal (heatKernel ς (q.1 - q.2)) * K (q.1, y) := fun y =>
    ((he.comp measurable_snd).mul hp).mul (hK.comp (measurable_fst.prodMk measurable_const))
  rw [heatJoin, lintegral_map hG measurable_snd, lintegral_withDensity_eq_lintegral_mul _ hw hG2,
    lintegral_withDensity_eq_lintegral_mul _ hK (hw.mul hG2), Measure.volume_eq_prod,
    lintegral_prod_symm _ (hK.mul (hw.mul hG2)).aemeasurable]
  rw [← lintegral_const_mul _ ?_]
  · refine lintegral_congr fun y => ?_
    have h1 : ∀ x', (K * (w * fun z : Plane × Plane => G z.2)) (x', y) =
        (c * G y) * ∫⁻ x, e x * ENNReal.ofReal (heatKernel ς (x' - x)) * K (x', y) := by
      intro x'
      simp only [Pi.mul_apply]
      rw [hw', lintegral_mul_const _
        (f := fun x => e x * ENNReal.ofReal (heatKernel ς (x' - x)))
        (he.mul (measurable_heat_left ς x'))]
      ring
    simp_rw [h1]
    rw [lintegral_const_mul _ (hF y).lintegral_prod_right',
      lintegral_lintegral_swap (hF y).aemeasurable]
    ring
  · refine Measurable.mul ?_ hG
    have h3 : Measurable fun q : (Plane × Plane) × Plane =>
        e q.1.2 * ENNReal.ofReal (heatKernel ς (q.2 - q.1.2)) * K (q.2, q.1.1) :=
      ((he.comp (measurable_snd.comp measurable_fst)).mul (measurable_heat_three' ς)).mul
        (hK.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
    have h4 := Measurable.lintegral_prod_right' (ν := (volume : Measure Plane))
      (f := fun q : (Plane × Plane) × Plane =>
        e q.1.2 * ENNReal.ofReal (heatKernel ς (q.2 - q.1.2)) * K (q.2, q.1.1)) h3
    exact Measurable.lintegral_prod_right' (ν := (volume : Measure Plane))
      (f := fun q : Plane × Plane =>
        ∫⁻ x', e q.2 * ENNReal.ofReal (heatKernel ς (x' - q.2)) * K (x', q.1)) h4


/-- The density of `ν_t`, split as `e^{-F} e^{H_t}`. -/
theorem heightDensity_eq {Ω : Type*} (H : ℝ → Ω → Height) (R t : ℝ) (ω : Ω) :
    (fun x => ENNReal.ofReal (Real.exp (H t ω x - smoothedHeight (R ^ 2) (H 0 ω) 0))) =
      fun x => ENNReal.ofReal (Real.exp (-smoothedHeight (R ^ 2) (H 0 ω) 0)) *
        ENNReal.ofReal (Real.exp (H t ω x)) := by
  funext x
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

/-- `ν_t(G) = e^{-F} ∫ e^{H_t} G`. -/
public theorem lintegral_heightMeasure {Ω : Type*} (H : ℝ → Ω → Height) (R t : ℝ) (ω : Ω)
    {G : Plane → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂(heightMeasure H R t ω) =
      ENNReal.ofReal (Real.exp (-smoothedHeight (R ^ 2) (H 0 ω) 0)) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (H t ω y)) * G y := by
  have he : Measurable fun x => ENNReal.ofReal (Real.exp (H t ω x)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (H t ω).continuous).measurable
  rw [heightMeasure, heightDensity_eq, lintegral_withDensity_eq_lintegral_mul _
    (f := fun x => ENNReal.ofReal (Real.exp (-smoothedHeight (R ^ 2) (H 0 ω) 0)) *
      ENNReal.ofReal (Real.exp (H t ω x))) (measurable_const.mul he) hG,
    ← lintegral_const_mul _ (f := fun y => ENNReal.ofReal (Real.exp (H t ω y)) * G y)
      (he.mul hG)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  ring

/-- `(ν_s •_ς 𝒵_{a,b})(G) = e^{-F} ∫ (∫∫ e^{H_s(x)} p_ς(x' - x) 𝒵_{a,b}(x', y)) G(y)`. -/
public theorem lintegral_heatJoin_heightMeasure {Ω : Type*} (H : ℝ → Ω → Height) (R s : ℝ)
    (ω : Ω) {K : Plane × Plane → ℝ≥0∞} (hK : Measurable K) {G : Plane → ℝ≥0∞}
    (hG : Measurable G) (ς : ℝ) :
    ∫⁻ y, G y ∂(heatJoin (heightMeasure H R s ω) ς (volume.withDensity K)) =
      ENNReal.ofReal (Real.exp (-smoothedHeight (R ^ 2) (H 0 ω) 0)) *
        ∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (H s ω x)) *
          ENNReal.ofReal (heatKernel ς (x' - x)) * K (x', y)) * G y := by
  have he : Measurable fun x => ENNReal.ofReal (Real.exp (H s ω x)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (H s ω).continuous).measurable
  rw [heightMeasure, heightDensity_eq]
  exact lintegral_heatJoin_withDensity he _ hK hG ς

/-- The numerator `∫ e^{H_t} G` is measurable in the sample point. -/
public theorem measurable_numerator {Ω : Type*} [MeasurableSpace Ω] {H : ℝ → Ω → Height}
    (hH : ∀ t, Measurable (H t)) (t : ℝ) {G : Plane → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun ω => ∫⁻ y, ENNReal.ofReal (Real.exp (H t ω y)) * G y := by
  have hev : Measurable (fun p : Height × Plane => p.1 p.2) := continuous_eval.measurable
  have h1 : Measurable fun p : Ω × Plane => ENNReal.ofReal (Real.exp (H t p.1 p.2)) * G p.2 :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (hev.comp (((hH t).comp measurable_fst).prodMk measurable_snd)))).mul
      (hG.comp measurable_snd)
  exact Measurable.lintegral_prod_right' (ν := (volume : Measure Plane))
    (f := fun p : Ω × Plane => ENNReal.ofReal (Real.exp (H t p.1 p.2)) * G p.2) h1

/-- The denominator `∫ (∫∫ e^{H_s(x)} p_ς(x' - x) K(x', y, ω)) G(y)` is measurable in the sample
point. -/
public theorem measurable_denominator {Ω : Type*} [MeasurableSpace Ω] {H : ℝ → Ω → Height}
    (hH : ∀ t, Measurable (H t)) (s ς : ℝ) {K : Plane → Plane → Ω → ℝ≥0∞}
    (hK : Measurable fun p : (Plane × Plane) × Ω => K p.1.1 p.1.2 p.2) {G : Plane → ℝ≥0∞}
    (hG : Measurable G) :
    Measurable fun ω => ∫⁻ y, (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (H s ω x)) *
      ENNReal.ofReal (heatKernel ς (x' - x)) * K x' y ω) * G y := by
  have hev : Measurable (fun p : Height × Plane => p.1 p.2) := continuous_eval.measurable
  have hp : Measurable fun q : ((Ω × Plane) × Plane) × Plane =>
      ENNReal.ofReal (heatKernel ς (q.2 - q.1.2)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  have he : Measurable fun q : ((Ω × Plane) × Plane) × Plane =>
      ENNReal.ofReal (Real.exp (H s q.1.1.1 q.1.2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hev.comp
      (((hH s).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst))))
  have hk : Measurable fun q : ((Ω × Plane) × Plane) × Plane => K q.2 q.1.1.2 q.1.1.1 :=
    hK.comp ((measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have h1 := Measurable.lintegral_prod_right' (ν := (volume : Measure Plane))
    (f := fun q : ((Ω × Plane) × Plane) × Plane => ENNReal.ofReal (Real.exp (H s q.1.1.1 q.1.2)) *
      ENNReal.ofReal (heatKernel ς (q.2 - q.1.2)) * K q.2 q.1.1.2 q.1.1.1) ((he.mul hp).mul hk)
  have h2 := Measurable.lintegral_prod_right' (ν := (volume : Measure Plane))
    (f := fun q : (Ω × Plane) × Plane => ∫⁻ x', ENNReal.ofReal (Real.exp (H s q.1.1 q.2)) *
      ENNReal.ofReal (heatKernel ς (x' - q.2)) * K x' q.1.2 q.1.1) h1
  exact Measurable.lintegral_prod_right' (ν := (volume : Measure Plane))
    (f := fun q : Ω × Plane => (∫⁻ x, ∫⁻ x', ENNReal.ofReal (Real.exp (H s q.1 x)) *
      ENNReal.ofReal (heatKernel ς (x' - x)) * K x' q.2 q.1) * G q.2)
    (h2.mul (hG.comp measurable_snd))

end KPZ.SHF.StationaryProof
