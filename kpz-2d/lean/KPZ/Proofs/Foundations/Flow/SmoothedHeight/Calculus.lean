module

public import KPZ.Statements.Foundations.SmoothedHeight
public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Time
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Calculus of the smoothed height and its maximiser

The partition function is a positive heat average. Its time derivative and the spatial
trace identity give the heat equation from Section 5.1 and the lifted second moment
from Section 6.1. The spatial first moment is Section 10.1.
-/

open MeasureTheory
open scoped ENNReal Laplacian RealInnerProductSpace ContDiff

namespace KPZ.Foundations.HeightHeat

private theorem density_toReal {s : ℝ} (hs : 0 < s) {h : Plane → ℝ} (x : Plane)
    (hp : 0 < heatAverage s (fun y => Real.exp (h y)) x) (y : Plane) :
    (ENNReal.ofReal (heatKernel s (x - y) * Real.exp (h y - smoothedHeight s h x))).toReal =
      heatKernel s (x - y) * Real.exp (h y) / heatAverage s (fun y => Real.exp (h y)) x := by
  rw [ENNReal.toReal_ofReal (mul_nonneg (kernel_pos hs _).le (Real.exp_pos _).le),
    smoothedHeight, Real.exp_sub, Real.exp_log (show 0 < ∫ y, heatKernel s (x - y) *
      Real.exp (h y) from hp)]
  unfold heatAverage
  ring

private theorem density_measurable (s : ℝ) {h : Plane → ℝ} (hm : Measurable h) (x : Plane) :
    Measurable (fun y => ENNReal.ofReal (heatKernel s (x - y) *
      Real.exp (h y - smoothedHeight s h x))) := by
  unfold heatKernel
  fun_prop

public theorem maximiser_integral_eq {s : ℝ} (hs : 0 < s) {h : Plane → ℝ} (hm : Measurable h)
    (x : Plane) (hp : 0 < heatAverage s (fun y => Real.exp (h y)) x) (f : Plane → ℝ) :
    (∫ y, f y ∂maximiser s h x) =
      heatAverage s (fun y => f y * Real.exp (h y)) x / heatAverage s (fun y => Real.exp (h y)) x := by
  rw [maximiser, integral_withDensity_eq_integral_toReal_smul (density_measurable s hm x)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [density_toReal hs x hp, smul_eq_mul, heatAverage, ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by ring

private theorem maximiser_integrable {s : ℝ} (hs : 0 < s) {h : Plane → ℝ} (hm : Measurable h)
    (x : Plane) (hp : 0 < heatAverage s (fun y => Real.exp (h y)) x) {f : Plane → ℝ}
    (hi : Integrable (fun y => heatKernel s (x - y) * (f y * Real.exp (h y)))) :
    Integrable f (maximiser s h x) := by
  rw [maximiser, integrable_withDensity_iff_integrable_smul' (density_measurable s hm x)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (hi.div_const (heatAverage s (fun y => Real.exp (h y)) x)).congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [density_toReal hs x hp, smul_eq_mul]
  ring

private theorem smoothed_semigroup {h : Height} {C : ℝ} (hC : ∀ y, h y ≤ C)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Plane) :
    smoothedHeight s (smoothedHeight t h) x = smoothedHeight (s + t) h x := by
  have he (y : Plane) : Real.exp (smoothedHeight t h y) =
      heatAverage t (fun z => Real.exp (h z)) y :=
    Real.exp_log (average_pos ht h.continuous.measurable hC y)
  unfold smoothedHeight
  change Real.log (heatAverage s (fun y => Real.exp (smoothedHeight t h y)) x) =
    Real.log (heatAverage (s + t) (fun y => Real.exp (h y)) x)
  simp_rw [he]
  congr 1
  apply heatAverage_comp (Real.measurable_exp.comp h.continuous.measurable) (B := Real.exp C) _ hs ht
  intro y
  change |Real.exp (h y)| ≤ Real.exp C
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (hC y)

private theorem smoothed_comparison {h h' : Height} {C C' c : ℝ} {s : ℝ} (hs : 0 < s)
    (hC : ∀ y, h y ≤ C) (hC' : ∀ y, h' y ≤ C') (hle : ∀ y, h' y ≤ h y + c) (x : Plane) :
    smoothedHeight s h' x ≤ smoothedHeight s h x + c := by
  let Z := heatAverage s (fun y => Real.exp (h y)) x
  let Z' := heatAverage s (fun y => Real.exp (h' y)) x
  have hp : 0 < Z := average_pos hs h.continuous.measurable hC x
  have hp' : 0 < Z' := average_pos hs h'.continuous.measurable hC' x
  have hi := average_integrable hs h.continuous.measurable hC x
  have hi' := average_integrable hs h'.continuous.measurable hC' x
  have hZ : Z' ≤ Z * Real.exp c := by
    unfold Z' Z heatAverage
    rw [← integral_mul_const]
    apply integral_mono hi' (hi.mul_const _)
    intro y
    dsimp only
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hle y)) (kernel_pos hs _).le
  change Real.log Z' ≤ Real.log Z + c
  rw [← Real.log_exp c, ← Real.log_mul hp.ne' (Real.exp_pos c).ne']
  exact Real.strictMonoOn_log.monotoneOn hp' (mul_pos hp (Real.exp_pos c)) hZ

end KPZ.Foundations.HeightHeat

namespace KPZ.Foundations

open HeightHeat

/-- The probability, smoothness, semigroup, derivative, moment and comparison laws for the
smoothed height. -/
public theorem smoothedHeightCalculus : SmoothedHeightCalculus.Stmt := by
  intro h hh s hs
  obtain ⟨C, hC⟩ := hh
  have hu (x : Plane) : h x ≤ C := (le_abs_self (h x)).trans (hC x)
  let g (x : Plane) := Real.exp (h x)
  let Z := heatAverage s g
  have hm := h.continuous.measurable
  have hg : Measurable g := Real.measurable_exp.comp hm
  have hb (x : Plane) : |g x| ≤ Real.exp C := by
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hu x)
  have hp (x : Plane) : 0 < Z x := average_pos hs hm hu x
  have htrace (x : Plane) :
      Δ (smoothedHeight s h) x + ‖fderiv ℝ (smoothedHeight s h) x‖ ^ 2 =
        s⁻¹ ^ 2 * (heatAverage s (fun y => ‖y - x‖ ^ 2 * g y) x / Z x) - 2 * s⁻¹ :=
    log_heat_laplacian hs hg hb hp x
  refine ⟨maximiser_probability hs hm hu, (heatAverage_contDiff hs hg hb).log
    (fun x => (hp x).ne'), ?_, fun t ht x => smoothed_semigroup hu hs ht x, ?_, ?_, ?_, ?_⟩
  · intro l hl a ha x
    have hper : IsPeriodic l g := fun a ha x => congrArg Real.exp (hl a ha x)
    exact congrArg Real.log (heatAverage_periodic s hper a ha x)
  · intro x
    have hd := (heatAverage_time_deriv hs hg hb x).log (hp x).ne'
    rw [htrace x]
    apply hd.congr_deriv
    change (heatAverage s (fun y => ‖y - x‖ ^ 2 * g y) x / (2 * s ^ 2) -
      Z x / s) / Z x = _
    have hz := (hp x).ne'
    field_simp
  · intro x e
    rw [maximiser_integral_eq hs hm x (hp x)]
    exact log_heat_fderiv_of_bounded hs hg hb (hp x) e
  · intro x
    refine ⟨maximiser_integrable hs hm x (hp x) (heatAverage_normsq_integrable hs hg hb x), ?_⟩
    rw [maximiser_integral_eq hs hm x (hp x), htrace x]
    change heatAverage s (fun y => ‖y - x‖ ^ 2 * g y) x / Z x = 2 * s + s ^ 2 *
      (s⁻¹ ^ 2 * (heatAverage s (fun y => ‖y - x‖ ^ 2 * g y) x / Z x) - 2 * s⁻¹)
    have hz := (hp x).ne'
    field_simp
    ring
  · intro h' hh' c hle x
    obtain ⟨C', hC'⟩ := hh'
    exact smoothed_comparison hs hu (fun y => (le_abs_self (h' y)).trans (hC' y)) hle x

end KPZ.Foundations
