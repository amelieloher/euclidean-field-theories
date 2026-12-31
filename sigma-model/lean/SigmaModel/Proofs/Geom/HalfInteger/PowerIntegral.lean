module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! Quadratic power integrals and positive Gaussian mixtures, P2:L3968–3970. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.HalfInteger

private theorem laplace_integral (p v : ℝ) (hp : 0 < p) (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-(v * t))) (Ioi 0) ∧
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1) * Real.exp (-(v * t)))) =
      ENNReal.ofReal (v ^ (-p) * Real.Gamma p) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := p - 1) (b := v) (by linarith) (by norm_num) hv
  simp only [Real.rpow_one, neg_mul] at hi
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp hv, one_div, Real.inv_rpow hv.le,
      Real.rpow_neg hv.le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

private noncomputable def weight (v p t : ℝ) : ℝ :=
  t ^ (p - 1) * Real.exp (-(v * t))

private noncomputable def kernel (v p t x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (weight v p t) * ENNReal.ofReal (Real.exp (-t * x ^ 2))

private theorem kernel_measurable (v p : ℝ) :
    Measurable (fun z : ℝ × ℝ => kernel v p z.1 z.2) := by
  unfold kernel weight
  fun_prop

private theorem kernel_laplace (v p x : ℝ) (hv : 0 < v) (hp : 0 < p) :
    (∫⁻ t in Ioi (0 : ℝ), kernel v p t x) =
      ENNReal.ofReal ((v + x ^ 2) ^ (-p) * Real.Gamma p) := by
  rw [← (laplace_integral p (v + x ^ 2) hp (by positivity)).2]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only
  rw [kernel, ← ENNReal.ofReal_mul (by unfold weight; positivity)]
  congr 1
  unfold weight
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem kernel_spatial (v p t : ℝ) (ht : 0 < t) :
    (∫⁻ x : ℝ, kernel v p t x) =
      ENNReal.ofReal (Real.sqrt Real.pi *
        (t ^ ((p - 1 / 2) - 1) * Real.exp (-(v * t)))) := by
  unfold kernel
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_mul_sq ht) (.of_forall fun _ => (Real.exp_pos _).le), integral_gaussian,
    ← ENNReal.ofReal_mul (by unfold weight; positivity)]
  congr 1
  unfold weight
  rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv]
  have he : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.le]
  rw [he]
  calc
    _ = Real.sqrt Real.pi * ((t ^ (p - 1) * t ^ (-(1 / 2 : ℝ))) *
        Real.exp (-(v * t))) := by ring
    _ = _ := by rw [← Real.rpow_add ht]; ring_nf

private theorem kernel_total (v p : ℝ) (hv : 0 < v) (hp : 1 / 2 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : ℝ, kernel v p t x) =
      ENNReal.ofReal (Real.sqrt Real.pi * (v ^ (-(p - 1 / 2)) *
        Real.Gamma (p - 1 / 2))) := by
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.sqrt Real.pi) *
        ENNReal.ofReal (t ^ ((p - 1 / 2) - 1) * Real.exp (-(v * t))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [kernel_spatial v p t ht, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop),
        (laplace_integral (p - 1 / 2) v (by linarith) hv).2,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- Exact continuum integral of a positive power of a quadratic denominator. -/
theorem quadratic_power_integral (v p : ℝ) (hv : 0 < v) (hp : 1 / 2 < p) :
    Integrable (fun x : ℝ => (v + x ^ 2) ^ (-p)) ∧
    (∫ x : ℝ, (v + x ^ 2) ^ (-p)) =
      Real.sqrt Real.pi * (v ^ (-(p - 1 / 2)) * Real.Gamma (p - 1 / 2)) /
        Real.Gamma p := by
  let F (x : ℝ) := (v + x ^ 2) ^ (-p)
  have hG : 0 < Real.Gamma p := Real.Gamma_pos_of_pos (by linarith)
  have he : (∫⁻ x : ℝ, ENNReal.ofReal (F x * Real.Gamma p)) =
      ENNReal.ofReal (Real.sqrt Real.pi * (v ^ (-(p - 1 / 2)) *
        Real.Gamma (p - 1 / 2))) := by
    calc
      _ = ∫⁻ x : ℝ, ∫⁻ t in Ioi (0 : ℝ), kernel v p t x := by
        simp_rw [kernel_laplace v p _ hv (by linarith)]
        rfl
      _ = _ := by
        rw [lintegral_lintegral_swap (f := fun x t => kernel v p t x)
          ((kernel_measurable v p).comp measurable_swap).aemeasurable,
          kernel_total v p hv hp]
  have hi : Integrable (fun x => F x * Real.Gamma p) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (.of_forall fun x => mul_nonneg (by dsimp [F]; positivity) hG.le)).1
    rw [he]
    exact ENNReal.ofReal_ne_top
  have hF : Integrable F := by
    convert hi.mul_const (Real.Gamma p)⁻¹ using 1
    ext x
    field_simp
  refine ⟨hF, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun x => mul_nonneg (by dsimp [F]; positivity) hG.le),
    integral_mul_const] at he
  have he' := ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (integral_nonneg fun x => by dsimp [F]; positivity) hG.le)
    (by positivity) |>.mp he
  exact (eq_div_iff hG.ne').2 he'

private theorem kernel_sum_le {ι : Type*} (z : ι → ℝ) (v p t : ℝ) (ht : 0 < t)
    (hs : Summable (fun l => Real.exp (-t * (z l) ^ 2)))
    (hle : (∑' l, Real.exp (-t * (z l) ^ 2)) ≤ ∫ x : ℝ, Real.exp (-t * x ^ 2)) :
    (∑' l, kernel v p t (z l)) ≤ ∫⁻ x : ℝ, kernel v p t x := by
  unfold kernel
  rw [ENNReal.tsum_mul_left, lintegral_const_mul _ (by fun_prop),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ht)
      (.of_forall fun _ => (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle) (by positivity)

/-- A quadrature bound for all positive Gaussians passes to positive quadratic powers. -/
theorem quadratic_power_sum_le {ι : Type*} [Countable ι] (z : ι → ℝ)
    (hgauss : ∀ t : ℝ, 0 < t →
      Summable (fun l => Real.exp (-t * (z l) ^ 2)) ∧
      (∑' l, Real.exp (-t * (z l) ^ 2)) ≤ ∫ x : ℝ, Real.exp (-t * x ^ 2))
    (v p : ℝ) (hv : 0 < v) (hp : 1 / 2 < p) :
    Summable (fun l => (v + (z l) ^ 2) ^ (-p)) ∧
    Integrable (fun x : ℝ => (v + x ^ 2) ^ (-p)) ∧
    (∑' l, (v + (z l) ^ 2) ^ (-p)) ≤ ∫ x : ℝ, (v + x ^ 2) ^ (-p) := by
  let F (x : ℝ) := (v + x ^ 2) ^ (-p)
  let G := Real.Gamma p
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith)
  have hF (x : ℝ) : 0 ≤ F x := by dsimp [F]; positivity
  obtain ⟨hi, _⟩ := quadratic_power_integral v p hv hp
  have hbound : (∑' l : ι, ENNReal.ofReal (F (z l) * G)) ≤
      ENNReal.ofReal ((∫ x, F x) * G) := by
    calc
      _ = ∫⁻ t in Ioi (0 : ℝ), ∑' l : ι, kernel v p t (z l) := by
        rw [lintegral_tsum (fun l => by unfold kernel weight; fun_prop)]
        simp_rw [kernel_laplace v p _ hv (by linarith)]
        rfl
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : ℝ, kernel v p t x := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        exact kernel_sum_le z v p t ht (hgauss t ht).1 (hgauss t ht).2
      _ = _ := by
        rw [lintegral_lintegral_swap (f := kernel v p)
          (kernel_measurable v p).aemeasurable]
        simp_rw [kernel_laplace v p _ hv (by linarith)]
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const G)
          (.of_forall fun x => mul_nonneg (hF x) hG.le), integral_mul_const]
  have hsG : Summable (fun l : ι => F (z l) * G) := by
    apply summable_of_sum_le (fun l => mul_nonneg (hF _) hG.le)
      (c := (∫ x, F x) * G)
    intro s
    have hb := le_trans (ENNReal.sum_le_tsum s) hbound
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (hF _) hG.le)] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg hF) hG.le)).1 hb
  have hs : Summable (fun l : ι => F (z l)) := by
    convert hsG.mul_right G⁻¹ using 1
    ext l
    field_simp
  refine ⟨hs, hi, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (hF _) hG.le) hsG,
    hs.tsum_mul_right] at hbound
  exact le_of_mul_le_mul_right
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg hF) hG.le)).1 hbound) hG

end SigmaModel.HalfInteger


