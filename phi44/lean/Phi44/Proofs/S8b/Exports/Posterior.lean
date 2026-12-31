module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The independent factors of the spin posterior

The potential of each spin given the first observation is that of
paper line 2488. The posterior factorization gives the sitewise
expectations used at lines 2656 and 2668.
-/

open MeasureTheory

namespace Phi44.Proofs

private theorem exports_tilted_add_const {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (c : ℝ) :
    μ.tilted (fun x => f x + c) = μ.tilted f := by
  unfold Measure.tilted
  congr 1
  funext x
  have hZ : (∫ y, Real.exp (f y + c) ∂μ) = Real.exp c * ∫ y, Real.exp (f y) ∂μ := by
    simp_rw [Real.exp_add, mul_comm (Real.exp (f _)) (Real.exp c), integral_const_mul]
  rw [hZ, Real.exp_add, mul_comm (Real.exp (f x)), mul_div_mul_left _ _ (Real.exp_pos c).ne']

private theorem exports_prod_tilted {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) :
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
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i s => Real.exp (f i s) / ∫ z, Real.exp (f i z)),
    ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact (tilted_apply_eq_ofReal_integral' _ (ht i)).symm
  · exact fun i _ => integral_nonneg fun _ => by positivity

/-- The two definitions of the first observation posterior agree by completing the square. -/
public theorem exports_spinConditionalLaw_eq_firstPosterior {N : ℕ} [NeZero N]
    (mass g : ℝ) (φ : TorusField N) :
    spinConditionalLaw N mass g φ = firstPosterior N mass g φ := by
  unfold spinConditionalLaw gibbsLaw firstPosterior
  let c := ∑ x, 32 * φ x ^ 2
  rw [show (fun ψ => -spinPotential N mass g φ ψ) =
      fun ψ => (∑ x, (-32 * (ψ x - φ x) ^ 2 - mass / 2 * ψ x ^ 2 - g / 4 * ψ x ^ 4)) + c by
    funext ψ
    simp only [spinPotential, ← Finset.sum_neg_distrib, c, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring, exports_tilted_add_const]

/-- Given the first observation, the spin law is the product of its one-site posteriors. -/
public theorem exports_spinConditionalLaw_eq_pi {N : ℕ} [NeZero N]
    (mass g : ℝ) (φ : TorusField N) :
    spinConditionalLaw N mass g φ =
      Measure.pi (fun x => singleSiteFirstPosterior mass g (φ x)) := by
  rw [exports_spinConditionalLaw_eq_firstPosterior]
  exact (exports_prod_tilted (fun x s =>
    -32 * (s - φ x) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4)).symm

/-- The conditional expectation of an additive spin observable is computed site by site. -/
public theorem exports_spinCondExp_sum {N : ℕ} [NeZero N] (hs : FirstObservationPosterior.site.Stmt)
    {mass g : ℝ} (hg : 0 < g) (φ : TorusField N)
    (F : TorusSite N → ℝ → ℂ) (hF : ∀ x, StronglyMeasurable (F x))
    (hI : ∀ x, Integrable (F x) (singleSiteFirstPosterior mass g (φ x))) :
    spinCondExp N mass g (fun ψ => ∑ x, F x (ψ x)) φ =
      ∑ x, ∫ s, F x s ∂singleSiteFirstPosterior mass g (φ x) := by
  classical
  let μ := spinConditionalLaw N mass g φ
  have hmap (x : TorusSite N) : μ.map (fun ψ => ψ x) = singleSiteFirstPosterior mass g (φ x) := by
    dsimp only [μ]
    rw [exports_spinConditionalLaw_eq_firstPosterior]
    exact (hs.1 N mass g hg φ x).2
  have hi (x : TorusSite N) : Integrable (fun ψ : TorusField N => F x (ψ x)) μ := by
    have hx := hI x
    rw [← hmap x] at hx
    exact hx.comp_aemeasurable (measurable_pi_apply x).aemeasurable
  change (∫ ψ, ∑ x, F x (ψ x) ∂μ) = _
  rw [integral_finsetSum _ (fun x _ => hi x)]
  exact Finset.sum_congr rfl fun x _ => by
    rw [← hmap x, integral_map_of_stronglyMeasurable (measurable_pi_apply x) (hF x)]

private noncomputable def siteLogWeight (mass g u s : ℝ) : ℝ :=
  -32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4

private theorem exports_site_power_raw_integrable {g : ℝ} (hg : 0 < g) (mass u : ℝ) (n : ℕ) :
    Integrable (fun s : ℝ => s ^ n * Real.exp (siteLogWeight mass g u s)) := by
  let c := (1 - mass / 2) ^ 2 / g
  have hh : Integrable (fun s : ℝ => s ^ n * Real.exp (-1 * s ^ 2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
      (b := 1) (s := (n : ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  apply (hh.norm.const_mul (Real.exp c)).mono' (by unfold siteLogWeight; fun_prop)
  filter_upwards [] with s
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hsq := mul_nonneg (show 0 ≤ g / 4 by positivity)
    (sq_nonneg (s ^ 2 - 2 * (1 - mass / 2) / g))
  unfold siteLogWeight
  dsimp only [c]
  field_simp [hg.ne'] at hsq ⊢
  nlinarith only [hsq, mul_nonneg hg.le (sq_nonneg (s - u))]

/-- Every polynomial moment used in the one-site posterior calculation exists. -/
public theorem exports_site_posterior_power_integrable {mass g u : ℝ} (hg : 0 < g) (n : ℕ) :
    Integrable (fun s : ℝ => s ^ n) (singleSiteFirstPosterior mass g u) := by
  have hden : Integrable (fun s : ℝ => Real.exp (siteLogWeight mass g u s)) := by
    simpa only [pow_zero, one_mul] using exports_site_power_raw_integrable hg mass u 0
  change Integrable (fun s : ℝ => s ^ n) (volume.tilted (siteLogWeight mass g u))
  exact (integrable_tilted_iff hden _).mpr (by
    simpa only [smul_eq_mul, mul_comm] using exports_site_power_raw_integrable hg mass u n)

/-- An exact first-order identity for the site posterior mean. Its linear term has
zero third derivative, so the bound for the third moment gains a factor of (g)
when used for the site's mean at line 2668. -/
public theorem exports_site_posterior_mean {mass g u : ℝ} (hg : 0 < g) (hm : -64 < mass) :
    (∫ s : ℝ, s ∂singleSiteFirstPosterior mass g u) =
      64 * u / (64 + mass) -
        g / (64 + mass) * ∫ s : ℝ, s ^ 3 ∂singleSiteFirstPosterior mass g u := by
  let ρ (s : ℝ) := Real.exp (siteLogWeight mass g u s)
  let μ := singleSiteFirstPosterior mass g u
  have hpow (n : ℕ) : Integrable (fun s : ℝ => s ^ n * ρ s) :=
    exports_site_power_raw_integrable hg mass u n
  have hρ : Integrable ρ := by simpa only [pow_zero, one_mul] using hpow 0
  have hder (s : ℝ) :
      HasDerivAt ρ ((64 * u - (64 + mass) * s - g * s ^ 3) * ρ s) s := by
    have h := hasDerivAt_id' s
    have hd := (((h.sub_const u).pow 2).const_mul (-32)).sub
        ((h.pow 2).const_mul (mass / 2)) |>.sub ((h.pow 4).const_mul (g / 4))
    unfold ρ siteLogWeight
    convert hd.exp using 1
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring
  have hi : Integrable (fun s : ℝ => (64 * u - (64 + mass) * s - g * s ^ 3) * ρ s) := by
    have hh := (((hρ.const_mul (64 * u)).sub ((hpow 1).const_mul (64 + mass))).sub ((hpow 3).const_mul g))
    apply hh.congr
    exact ae_of_all _ fun s => by simp only [Pi.sub_apply]; ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hder hi hρ
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hρ
  have hlin : Integrable (fun s : ℝ => s) μ := by
    simpa only [pow_one] using exports_site_posterior_power_integrable (mass := mass) (u := u) hg 1
  have hcub := exports_site_posterior_power_integrable (mass := mass) (u := u) hg 3
  have hzero : (∫ s : ℝ, 64 * u - (64 + mass) * s - g * s ^ 3 ∂μ) = 0 := by
    change (∫ s : ℝ, 64 * u - (64 + mass) * s - g * s ^ 3
      ∂volume.tilted (siteLogWeight mass g u)) = 0
    rw [integral_tilted]
    simp only [div_eq_inv_mul, smul_eq_mul]
    rw [show (fun s : ℝ => (∫ x, ρ x)⁻¹ * ρ s * (64 * u - (64 + mass) * s - g * s ^ 3)) =
        (fun s : ℝ => (∫ x, ρ x)⁻¹ * ((64 * u - (64 + mass) * s - g * s ^ 3) * ρ s)) by
      funext s
      ring]
    rw [integral_const_mul, hz, mul_zero]
  have h1 : Integrable (fun s : ℝ => 64 * u - (64 + mass) * s) μ :=
    (integrable_const _).sub (hlin.const_mul _)
  rw [integral_sub h1 (hcub.const_mul _), integral_sub (integrable_const _) (hlin.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hzero
  change (∫ s : ℝ, s ∂μ) = _
  rw [div_mul_eq_mul_div, ← sub_div]
  apply (eq_div_iff (by linarith : 64 + mass ≠ 0)).mpr
  linarith only [hzero]

end Phi44.Proofs
