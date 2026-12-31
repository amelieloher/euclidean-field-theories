module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Foundations.Flow.Weak.Gaussian
import KPZ.Proofs.Foundations.Flow.Weak.HeatStep
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Sec08.MomentKernels.Potential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Gaussian readouts of heat smoothing

The lift of the maximiser from Section 2.1 is a tilted planar Gaussian.
The fixed standard Gaussian representation also gives the limit at zero smoothing time.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Laplacian RealInnerProductSpace

namespace KPZ.ValueProof

open Foundations HeightHeat

/-- Heat averaging as translation and dilation of a standard Gaussian. -/
private theorem heatAverage_gaussian {s : ℝ} (hs : 0 < s) (x : Plane) (f : Plane → ℝ)
    (hf : Measurable f) :
    heatAverage s f x = ∫ z, f (x + Real.sqrt s • z) ∂stdGaussian Plane := by
  let v : ℝ≥0 := ⟨s, hs.le⟩
  have hm : Measurable (fun z : Plane => x + Real.sqrt s • z) := by fun_prop
  have hk : Measurable (fun z : Plane => ENNReal.ofReal (heatKernel s (z - x))) := by
    unfold heatKernel
    fun_prop
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    show (stdGaussian Plane).map (fun z => x + Real.sqrt s • z) =
      volume.withDensity (fun z => ENNReal.ofReal (heatKernel s (z - x))) from
        split_gaussian_density x v (fun hv => hs.ne' (congrArg NNReal.toReal hv)),
    integral_withDensity_eq_integral_toReal_smul hk (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold heatAverage
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (kernel_pos hs _).le, smul_eq_mul]
  simp only [heatKernel, ← norm_neg (z - x), neg_sub]

/-- The expected test under the maximiser as a ratio of Gaussian averages. -/
private theorem maximiser_gaussian {s : ℝ} (hs : 0 < s) (h : Height) (x : Plane) (f : Plane → ℝ)
    (hf : Measurable f) (hC : ∃ C : ℝ, ∀ y, |h y| ≤ C) :
    let a (z : Plane) := x + Real.sqrt s • z
    (∫ y, f y ∂maximiser s h x) =
      (∫ z, f (a z) * Real.exp (h (a z)) ∂stdGaussian Plane) /
        ∫ z, Real.exp (h (a z)) ∂stdGaussian Plane := by
  intro a
  obtain ⟨C, hC⟩ := hC
  have hp := average_pos hs h.continuous.measurable (fun y => (le_abs_self _).trans (hC y)) x
  have hm : Measurable (fun y => f y * Real.exp (h y)) := hf.mul h.continuous.measurable.exp
  rw [maximiser_integral_eq hs h.continuous.measurable x hp f,
    heatAverage_gaussian hs x _ hm, heatAverage_gaussian hs x _ h.continuous.measurable.exp]

private theorem continuous_gaussian_average {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {F : ℝ → A → ℝ} (hF : ∀ s, Measurable (F s))
    (hcont : ∀ z, Continuous fun s => F s z) {B : ℝ}
    (hB : ∀ s z, ‖F s z‖ ≤ B) :
    Continuous (fun s => ∫ z, F s z ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply continuousAt_of_dominated (bound := fun _ => B)
  · exact Eventually.of_forall fun t => (hF t).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall (hB t)
  · exact integrable_const _
  · exact Eventually.of_forall fun z => (hcont z).continuousAt

private theorem tilted_product_gaussian {s : ℝ} (hs : 0 < s) (h : Height)
    (hC : ∃ C : ℝ, ∀ y, |h y| ≤ C) (W : Plane → ℝ) (hw : Measurable W)
    {B : ℝ} (hB : ∀ y, |W y| ≤ B) :
    let a (z : Plane) := Real.sqrt s • z
    (∫ x, ∫ y, W (x - y) ∂maximiser s h 0 ∂maximiser s h 0) =
      (∫ p : Plane × Plane, W (a p.1 - a p.2) * Real.exp (h (a p.1)) * Real.exp (h (a p.2))
        ∂(stdGaussian Plane).prod (stdGaussian Plane)) /
        (∫ z, Real.exp (h (a z)) ∂stdGaussian Plane) ^ 2 := by
  intro a
  obtain ⟨C, hC⟩ := hC
  let _ : IsProbabilityMeasure (maximiser s h 0) := (smoothedHeightCalculus h ⟨C,hC⟩ s hs).1 0
  let Q := stdGaussian Plane
  let Z := ∫ z, Real.exp (h (a z)) ∂Q
  have hma : Measurable a := by unfold a; fun_prop
  have hmexp : Measurable (fun z => Real.exp (h (a z))) := (h.continuous.measurable.comp hma).exp
  have hWm : Measurable (fun p : Plane × Plane => W (p.1 - p.2)) :=
    hw.comp (measurable_fst.sub measurable_snd)
  have hInner : Measurable (fun x => ∫ y, W (x - y) ∂maximiser s h 0) :=
    (hWm.stronglyMeasurable.integral_prod_right' (ν := maximiser s h 0)).measurable
  rw [maximiser_gaussian hs h 0 _ hInner ⟨C, hC⟩]
  have hInner' (x : Plane) : (∫ y, W (x - y) ∂maximiser s h 0) =
      (∫ z, W (x - a z) * Real.exp (h (a z)) ∂Q) / Z := by
    have hm : Measurable (fun y => W (x - y)) := hw.comp (measurable_const.sub measurable_id)
    simpa only [zero_add] using maximiser_gaussian hs h 0 (fun y => W (x - y)) hm ⟨C, hC⟩
  simp only [zero_add, hInner']
  change (∫ z, ((∫ y, W (a z - a y) * Real.exp (h (a y)) ∂Q) / Z) * Real.exp (h (a z)) ∂Q) / Z = _
  let F (p : Plane × Plane) := W (a p.1 - a p.2) * Real.exp (h (a p.1)) * Real.exp (h (a p.2))
  have hm : Measurable F := ((hw.comp ((hma.comp measurable_fst).sub (hma.comp measurable_snd))).mul
    (hmexp.comp measurable_fst)).mul (hmexp.comp measurable_snd)
  have hi : Integrable F (Q.prod Q) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (B * Real.exp C * Real.exp C) ?_
    filter_upwards with p
    have hex (z : Plane) : Real.exp (h (a z)) ≤ Real.exp C :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (hC _))
    have hBn := (abs_nonneg _).trans (hB 0)
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      (mul_le_mul (hB _) (hex _) (Real.exp_pos _).le hBn)
      (hex _) (Real.exp_pos _).le (mul_nonneg hBn (Real.exp_pos _).le)
  rw [integral_prod F hi]
  have he (z : Plane) :
      ((∫ y, W (a z - a y) * Real.exp (h (a y)) ∂Q) / Z) * Real.exp (h (a z)) =
        (∫ y, F (z,y) ∂Q) / Z := by
    have hfact (y : Plane) : F (z,y) = (W (a z - a y) * Real.exp (h (a y))) * Real.exp (h (a z)) := by
      unfold F
      ring
    simp_rw [hfact, integral_mul_const]
    ring
  simp_rw [he, integral_div, div_div, ← pow_two]
  rfl

/-- A continuous extension to zero of the pairing for fixed initial height. -/
public theorem pairing_continuous_extension (h : Height) (hC : ∃ C : ℝ, ∀ y, |h y| ≤ C)
    (W : Plane → ℝ) (hw : Continuous W) {B : ℝ} (hB : ∀ y, |W y| ≤ B) :
    ∃ E : ℝ → ℝ, Continuous E ∧ E 0 = W 0 ∧
      ∀ s : ℝ, 0 < s →
        E s = ∫ x, ∫ y, W (x - y) ∂maximiser s h 0 ∂maximiser s h 0 := by
  obtain ⟨C, hC⟩ := hC
  let Q := stdGaussian Plane
  let a (s : ℝ) (z : Plane) := Real.sqrt s • z
  let E (s : ℝ) (z : Plane) := Real.exp (h (a s z))
  let F (s : ℝ) (p : Plane × Plane) :=
    W (a s p.1 - a s p.2) * E s p.1 * E s p.2
  have ha (s : ℝ) : Continuous (a s) := by unfold a; fun_prop
  have hEm (s : ℝ) : Continuous (E s) :=
    Real.continuous_exp.comp (h.continuous.comp (ha s))
  have hEc (z : Plane) : Continuous (fun s => E s z) :=
    Real.continuous_exp.comp (h.continuous.comp (Real.continuous_sqrt.smul continuous_const))
  have hEb (s : ℝ) (z : Plane) : ‖E s z‖ ≤ Real.exp C := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC _))
  have hFm (s : ℝ) : Continuous (F s) := by
    exact ((hw.comp (((ha s).comp continuous_fst).sub ((ha s).comp continuous_snd))).mul
      ((hEm s).comp continuous_fst)).mul ((hEm s).comp continuous_snd)
  have hFc (p : Plane × Plane) : Continuous (fun s => F s p) := by
    have ha (z : Plane) : Continuous (fun s => a s z) := Real.continuous_sqrt.smul continuous_const
    exact ((hw.comp ((ha p.1).sub (ha p.2))).mul (hEc p.1)).mul (hEc p.2)
  have hFb (s : ℝ) (p : Plane × Plane) : ‖F s p‖ ≤ B * Real.exp C * Real.exp C := by
    simp only [F, norm_mul]
    exact mul_le_mul
      (mul_le_mul (by simpa only [Real.norm_eq_abs] using hB (a s p.1 - a s p.2))
        (hEb s p.1) (norm_nonneg _) ((abs_nonneg _).trans (hB 0)))
      (hEb s p.2) (norm_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hB 0)) (Real.exp_pos _).le)
  have hpos (s : ℝ) : 0 < ∫ z, E s z ∂Q := by
    have hI : Integrable (E s) Q := Integrable.of_bound (hEm s).aestronglyMeasurable _ (Eventually.of_forall (hEb s))
    have hm : (∫ z, Real.exp (-C) ∂Q) ≤ ∫ z, E s z ∂Q :=
      integral_mono (integrable_const _) hI (fun z => Real.exp_le_exp.mpr (abs_le.mp (hC _)).1)
    simpa only [integral_const, probReal_univ, one_smul] using (lt_of_lt_of_le (Real.exp_pos _) (by
      simpa only [integral_const, probReal_univ, one_smul] using hm : Real.exp (-C) ≤ _))
  refine ⟨fun s => (∫ p, F s p ∂Q.prod Q) / (∫ z, E s z ∂Q) ^ 2, ?_, ?_, ?_⟩
  · exact (continuous_gaussian_average (fun s => (hFm s).measurable) hFc hFb).div
      ((continuous_gaussian_average (fun s => (hEm s).measurable) hEc hEb).pow 2)
      (fun s => pow_ne_zero _ (hpos s).ne')
  · simp only [F, E, a, Real.sqrt_zero, zero_smul, sub_self, integral_const, probReal_univ, one_smul]
    field_simp [Real.exp_ne_zero]
  · intro s hs
    exact (tilted_product_gaussian hs h ⟨C, hC⟩ W hw.measurable hB).symm

/-- Bounds for the spatial gradient and the time derivative on a positive time interval. -/
public theorem smoothed_jet_bounds {s : ℝ} (hs : 0 < s) {h : Height} {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) (x : Plane) :
    ‖fderiv ℝ (smoothedHeight s h) x‖ ≤ 3 * Real.exp (2 * C) / Real.sqrt s ∧
    ‖(Δ (smoothedHeight s h) x + ‖fderiv ℝ (smoothedHeight s h) x‖ ^ 2) / 2‖ ≤
      (1 + Real.exp (2 * C)) / s := by
  let Q := stdGaussian Plane
  let a (z : Plane) := x + Real.sqrt s • z
  let E (z : Plane) := Real.exp (h (a z))
  let Z := ∫ z, E z ∂Q
  have ha : Continuous a := by unfold a; fun_prop
  have hEm : Measurable E := (h.continuous.comp ha).measurable.exp
  have hEb (z : Plane) : E z ≤ Real.exp C := Real.exp_le_exp.mpr ((le_abs_self _).trans (hC _))
  have hEpos (z : Plane) : 0 < E z := Real.exp_pos _
  have hZ : Real.exp (-C) ≤ Z := by
    have hi : Integrable E Q := Integrable.of_bound hEm.aestronglyMeasurable _ (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hEpos z).le]
      exact hEb z)
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const (Real.exp (-C))) hi
        (fun z => Real.exp_le_exp.mpr (abs_le.mp (hC _)).1)
  have hZp : 0 < Z := (Real.exp_pos _).trans_le hZ
  have hQ₂ : Integrable (fun z : Plane => ‖z‖ ^ 2) Q :=
    (IsGaussian.memLp_id Q 2 (by simp)).integrable_norm_pow'
  have hQ₃ : Integrable (fun z : Plane => 1 + ‖z‖ ^ 2) Q := (integrable_const (1 : ℝ)).add hQ₂
  have hQ₃' : (∫ z, 1 + ‖z‖ ^ 2 ∂Q) = 3 := by
    rw [integral_add (integrable_const (1 : ℝ)) hQ₂]
    simp only [integral_const, probReal_univ, one_smul, Q, flowWeak_gaussian_norm_sq]
    norm_num
  have hcalc := smoothedHeightCalculus h ⟨C,hC⟩ s hs
  have hrad : (∫ y, ‖y - x‖ ^ 2 ∂maximiser s h x) ≤ 2 * s * Real.exp (2 * C) := by
    rw [maximiser_gaussian hs h x _ (by fun_prop) ⟨C,hC⟩]
    change (∫ z, ‖a z - x‖ ^ 2 * E z ∂Q) / Z ≤ _
    have hb (z : Plane) : ‖a z - x‖ ^ 2 = s * ‖z‖ ^ 2 := by
      simp only [a, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hs.le]
    have hn : (∫ z, ‖a z - x‖ ^ 2 * E z ∂Q) ≤ 2 * s * Real.exp C := by
      calc
        _ ≤ ∫ z, (s * Real.exp C) * ‖z‖ ^ 2 ∂Q :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hEpos z).le)
            (hQ₂.const_mul _) (Eventually.of_forall fun z => by
              dsimp only
              rw [hb]
              calc
                _ ≤ (s * ‖z‖ ^ 2) * Real.exp C :=
                  mul_le_mul_of_nonneg_left (hEb z) (by positivity)
                _ = _ := by ring)
        _ = _ := by dsimp only [Q]; rw [integral_const_mul, flowWeak_gaussian_norm_sq]; ring
    calc
      _ ≤ (2 * s * Real.exp C) / Real.exp (-C) :=
        div_le_div_of_nonneg_right hn hZp.le |>.trans
          (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hZ)
      _ = _ := by rw [Real.exp_neg, div_inv_eq_mul, mul_assoc (2 * s), ← Real.exp_add, two_mul C]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro e
    rw [hcalc.2.2.2.2.2.1 x e,
      maximiser_gaussian hs h x _ (by fun_prop) ⟨C,hC⟩, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    change s⁻¹ * ‖(∫ z, ⟪a z - x, e⟫ * E z ∂Q) / Z‖ ≤ _
    simp only [norm_div, Real.norm_of_nonneg hZp.le]
    have hb (z : Plane) : ‖⟪a z - x, e⟫ * E z‖ ≤
        (Real.sqrt s * ‖e‖ * Real.exp C) * (1 + ‖z‖ ^ 2) := by
      rw [norm_mul, Real.norm_of_nonneg (hEpos z).le]
      have h := norm_inner_le_norm (𝕜 := ℝ) (a z - x) e
      simp only [a, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
      have hh := mul_le_mul h (hEb z) (hEpos z).le (by positivity)
      simp only [a, add_sub_cancel_left]
      refine hh.trans ?_
      calc
        _ = (Real.sqrt s * ‖e‖ * Real.exp C) * ‖z‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖z‖ - 1)]) (by positivity)
    have hn : ‖∫ z, ⟪a z - x, e⟫ * E z ∂Q‖ ≤ Real.sqrt s * ‖e‖ * Real.exp C * 3 := by
      refine (norm_integral_le_of_norm_le (hQ₃.const_mul _) (Eventually.of_forall hb)).trans_eq ?_
      rw [integral_const_mul, hQ₃']
    refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hn hZp.le).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hZ)) (by positivity) |>.trans_eq ?_
    rw [Real.exp_neg, div_inv_eq_mul]
    have he : Real.exp (2 * C) = Real.exp C * Real.exp C := by rw [two_mul, Real.exp_add]
    rw [he]
    field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne']
    rw [Real.sq_sqrt hs.le]
  · have hm := (hcalc.2.2.2.2.2.2.1 x).2
    have hnon := integral_nonneg (μ := maximiser s h x) (fun y => sq_nonneg ‖y - x‖)
    let L := Δ (smoothedHeight s h) x + ‖fderiv ℝ (smoothedHeight s h) x‖ ^ 2
    have hlo : -(2 / s) ≤ L := by
      have hh : -(2 * s) ≤ (L * s) * s := by dsimp only [L]; nlinarith only [hm, hnon]
      have hh' : -2 * s ≤ (L * s) * s := by simpa only [neg_mul] using hh
      have hh'' := le_of_mul_le_mul_right hh' hs
      rw [← neg_div]
      exact (div_le_iff₀ hs).mpr hh'' 
    have hhi : L ≤ 2 * Real.exp (2 * C) / s := by
      apply (le_div_iff₀ hs).mpr
      have hh : (L * s) * s ≤ (2 * Real.exp (2 * C)) * s := by
        change _ = 2 * s + s ^ 2 * L at hm
        nlinarith only [hm, hrad, hs]
      exact le_of_mul_le_mul_right hh hs
    change ‖L / 2‖ ≤ _
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hlo, div_nonneg (Real.exp_pos (2*C)).le hs.le,
        show (1 + Real.exp (2*C)) / s = 1 / s + Real.exp (2*C) / s by rw [add_div],
        show 2 / s = 2 * (1 / s) by ring],
      by linarith only [hhi, div_nonneg zero_le_one hs.le,
        show (1 + Real.exp (2*C)) / s = 1 / s + Real.exp (2*C) / s by rw [add_div],
        show 2 * Real.exp (2*C) / s = 2 * (Real.exp (2*C) / s) by ring]⟩

/-- The short-time right derivative and a bound on the difference quotient. -/
public theorem smoothed_at_zero_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 0 < l → l < ⊤ → ∀ {h : Height},
      IsPeriodic l h → ContDiff ℝ 3 h → ∀ {b : ℝ},
      (∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ b) →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ x : Plane,
      let slope := (smoothedHeight s h x - h x) / s
      |slope - (Δ (h : Plane → ℝ) x + ‖fderiv ℝ h x‖ ^ 2) / 2| ≤
        C * Real.exp (3 * osc h) * (1 + b) ^ 6 * Real.sqrt s ∧
      |slope| ≤ C * Real.exp (2 * osc h) * (1 + b) ^ 3 := by
  obtain ⟨C, hC, h⟩ := flowWeak_heat_step
  refine ⟨C, hC, ?_⟩
  intro l hl hlt g hg hsm b hb s hs hs₁ x
  obtain ⟨he, hsize⟩ := h l hl hlt (osc g) b g hg hsm le_rfl hb s hs hs₁ x
  let A := ∫ z, Real.exp (g (x + Real.sqrt s • z) - g x) ∂stdGaussian Plane
  have heA : Real.log A = smoothedHeight s g x - g x := by
    obtain ⟨B,hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := g) hg
    have hp := average_pos hs g.continuous.measurable (fun y => (le_abs_self _).trans (hB y)) x
    have hm : Measurable fun y => Real.exp (g y) := g.continuous.measurable.exp
    have eA : A = heatAverage s (fun y => Real.exp (g y)) x * Real.exp (-g x) := by
      unfold A
      simp only [sub_eq_add_neg, Real.exp_add, integral_mul_const, heatAverage_gaussian hs x _ hm]
    change 0 < heatAverage s (fun y => Real.exp (g y)) x at hp
    rw [eA, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]
    rfl
  change _ ≤ _ ∧ _
  constructor
  · have hh := (div_le_div_of_nonneg_right he hs.le : _)
    change |Real.log A - s / 2 * (Δ (g : Plane → ℝ) x + ‖fderiv ℝ g x‖ ^ 2)| / s ≤ _ at hh
    rw [heA] at hh
    have hpow : s ^ (3 / 2 : ℝ) = Real.sqrt s * s := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hpow, ← mul_assoc (C * Real.exp (3 * osc g) * (1 + b) ^ 6), mul_div_cancel_right₀ _ hs.ne'] at hh
    convert hh using 1
    calc
      _ = |(smoothedHeight s g x - g x - s / 2 * (Δ (g : Plane → ℝ) x + ‖fderiv ℝ g x‖ ^ 2)) / s| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_div, abs_of_pos hs]
  · have hh := div_le_div_of_nonneg_right hsize hs.le
    change |Real.log A| / s ≤ _ at hh
    rw [heA, mul_div_cancel_right₀ _ hs.ne'] at hh
    simpa only [abs_div, abs_of_pos hs] using hh

end KPZ.ValueProof
