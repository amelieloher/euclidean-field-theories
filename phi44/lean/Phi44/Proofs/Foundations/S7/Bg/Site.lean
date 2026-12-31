module

public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The site posterior and its Gaussian specialization (paper lines 910–916 and 2280). -/

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

private theorem quartic_bound {g : ℝ} (hg : 0 < g) (mass s : ℝ) :
    -mass / 2 * s ^ 2 - g / 4 * s ^ 4 ≤ (1 - mass / 2) ^ 2 / g - s ^ 2 := by
  have h := mul_nonneg (show 0 ≤ g / 4 by positivity)
    (sq_nonneg (s ^ 2 - 2 * (1 - mass / 2) / g))
  field_simp [hg.ne'] at h ⊢
  nlinarith only [h]

public theorem firstPosteriorSite_integrable (mass g u : ℝ) (hg : 0 < g) :
    Integrable (fun s : ℝ => Real.exp (-32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4)) := by
  let c := (1 - mass / 2) ^ 2 / g
  have h := (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp c)
  apply h.mono' (by fun_prop)
  filter_upwards [] with s
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hq := quartic_bound hg mass s
  nlinarith only [hq, sq_nonneg (s - u)]

private theorem prod_tilted {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) :
    Measure.pi (fun i => (volume : Measure ℝ).tilted (f i)) =
      (volume : Measure (ι → ℝ)).tilted (fun s => ∑ i, f i (s i)) := by
  classical
  apply Measure.pi_eq
  intro t ht
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi ht)]
  have he (s : ι → ℝ) : Real.exp (∑ i, f i (s i)) = ∏ i, Real.exp (f i (s i)) :=
    Real.exp_sum _ _
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (fun i s => Real.exp (f i s))]
  simp_rw [← Finset.prod_div_distrib]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun i s => Real.exp (f i s) / ∫ z, Real.exp (f i z)),
    ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact (tilted_apply_eq_ofReal_integral' _ (ht i)).symm
  · exact fun i _ => integral_nonneg fun _ => by positivity

private theorem zero_posterior (mass u : ℝ) (hm : -64 < mass) :
    Integrable (fun s : ℝ => Real.exp (-32 * (s - u) ^ 2 - mass / 2 * s ^ 2)) ∧
      singleSiteFirstPosterior mass 0 u =
        gaussianReal (64 * u / (64 + mass)) (Real.toNNReal ((64 + mass)⁻¹)) := by
  let a : ℝ := 64 + mass
  let m : ℝ := 64 * u / a
  let v := Real.toNNReal a⁻¹
  have ha : 0 < a := by dsimp [a]; linarith
  have hv : (v : ℝ) = a⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr ha.le)
  have hv₀ : v ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv
    exact (inv_ne_zero ha.ne') hv.symm
  let c := Real.exp (a / 2 * m ^ 2 - 32 * u ^ 2) * √(2 * Real.pi * v)
  have hc : 0 < c := by
    have hvr : 0 < (v : ℝ) := hv.trans_gt (inv_pos.mpr ha)
    exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have he (s : ℝ) : Real.exp (-32 * (s - u) ^ 2 - mass / 2 * s ^ 2) =
      c * gaussianPDFReal m v s := by
    unfold c gaussianPDFReal
    have hroot : √(2 * Real.pi * (v : ℝ)) ≠ 0 := by
      rw [hv]
      positivity
    rw [mul_assoc, ← mul_assoc (√(2 * Real.pi * (v : ℝ))), mul_inv_cancel₀ hroot,
      one_mul, ← Real.exp_add, hv]
    congr 1
    dsimp [m]
    field_simp [ha.ne']
    dsimp [a]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [he] using (integrable_gaussianPDFReal m v).const_mul c
  · change singleSiteFirstPosterior mass 0 u = gaussianReal m v
    rw [singleSiteFirstPosterior, gaussianReal_of_var_ne_zero _ hv₀]
    simp only [zero_div, zero_mul, sub_zero]
    ext t ht
    rw [tilted_apply_eq_ofReal_integral' _ ht, withDensity_apply _ ht]
    simp_rw [he, integral_const_mul, integral_gaussianPDFReal_eq_one _ hv₀, mul_one,
      mul_div_cancel_left₀ _ hc.ne']
    exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal m v).restrict
      (Filter.Eventually.of_forall (gaussianPDFReal_nonneg m v))

public theorem firstObservationPosteriorSite : FirstObservationPosterior.site.Stmt := by
  refine ⟨?_, zero_posterior⟩
  intro L _ mass g hg u x
  let f (i : TorusSite L) (s : ℝ) := -32 * (s - u i) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4
  have hf i := firstPosteriorSite_integrable mass g (u i) hg
  refine ⟨hf x, ?_⟩
  let μ i := (volume : Measure ℝ).tilted (f i)
  let (i : TorusSite L) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_tilted (hf i)
  change ((volume : Measure (TorusField L)).tilted (fun s => ∑ i, f i (s i))).map
    (Function.eval x) = μ x
  rw [← prod_tilted f]
  exact (measurePreserving_eval (μ := μ) x).map_eq

end Phi44.Proofs
