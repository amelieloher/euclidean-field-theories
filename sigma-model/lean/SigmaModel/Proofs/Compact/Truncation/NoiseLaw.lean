module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import SigmaModel.Proofs.Bg.Sphere.Polar.Polar
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# CompactNoiseLaw (P2:L1095–1099)
Cap estimates give the one-spin normalizer; rotation symmetry and product
integration identify the density on every grid.
-/

public section

open SigmaModel.Compact MeasureTheory Set Metric
open scoped ENNReal

namespace SigmaModel
namespace CompactTruncation

noncomputable section

private def density {n : ℕ} (d : Tests) (b : ℝ) (u v : Sph n) : ℝ :=
  Real.exp (-b * (dist v u ^ 2 / 2 + d.ζ * d.B (d.h * d.δ) (dist v u))) *
    d.noiseCut.f (dist v u)

private theorem density_continuous {n : ℕ} (d : Tests) (b : ℝ) (u : Sph n) :
    Continuous (density d b u) := by
  have hp := (penalty_smooth d (d.h * d.δ)).continuous
  have hc := d.noiseCut.smooth.continuous
  unfold density
  fun_prop

private theorem density_nonneg {n : ℕ} (d : Tests) (b : ℝ) (u v : Sph n) :
    0 ≤ density d b u v :=
  mul_nonneg (Real.exp_nonneg _) (d.noiseCut.bounds _).1

private theorem density_integrable {n : ℕ} (hn : 0 < n) (d : Tests) (b : ℝ) (u : Sph n) :
    Integrable (density d b u) (sphUnif n) := by
  let := isProbabilityMeasure_sphUnif hn
  exact (density_continuous d b u).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem density_integral_eq {n : ℕ} (d : Tests) (b : ℝ) (u w : Sph n) :
    (∫ v, density d b u v ∂sphUnif n) = ∫ v, density d b w v ∂sphUnif n := by
  obtain ⟨g, hg⟩ := Bg.SpherePolar.exists_spinRotation u w
  have h := (Bg.SpherePolar.spinRotation_measurePreserving g).integral_comp
    (Bg.SpherePolar.spinRotation g).measurableEmbedding (density d b w)
  simpa only [density, ← hg, Bg.SpherePolar.spinRotation_dist] using h

private theorem gaussian_upper {n : ℕ} (hn : 0 < n) (d : Tests) (hd : d.Valid)
    (b : ℝ) (hb : 1 ≤ b) (u : Sph n) :
    (∫ v, density d b u v ∂sphUnif n) ≤
      ∫ v, Real.exp (-b * dist u v ^ 2 / 2) ∂sphUnif n := by
  let := isProbabilityMeasure_sphUnif hn
  obtain ⟨hh, _, hζ, _, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hd
  have hcont : Continuous (fun v : Sph n => Real.exp (-b * dist u v ^ 2 / 2)) := by
    fun_prop
  apply integral_mono (density_integrable hn d b u)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro v
  unfold density
  calc
    _ ≤ Real.exp (-b * (dist v u ^ 2 / 2 + d.ζ * d.B (d.h * d.δ) (dist v u))) :=
      mul_le_of_le_one_right (Real.exp_nonneg _) (d.noiseCut.bounds _).2
    _ ≤ _ := by
      change _ ≤ Real.exp (-b * dist u v ^ 2 / 2)
      rw [dist_comm u v, Real.exp_le_exp]
      have hpen := mul_nonneg hζ.le (penalty_nonneg d (s := d.h * d.δ)
        (t := dist v u) (mul_pos hh hδ))
      nlinarith [mul_nonneg (show 0 ≤ b by linarith) hpen]

private theorem small_ball_lower {n : ℕ} (hn : 0 < n) (d : Tests) (hd : d.Valid)
    {a c : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (haν : a ≤ d.ν₀)
    (has : a ≤ Real.sqrt (d.h * d.δ)) (hc : 0 < c)
    (hcap : ∀ (v : Sph n) r, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ (n - 1)) ≤ sphUnif n (ball v r))
    (b : ℝ) (hb : 1 ≤ b) (u : Sph n) :
    Real.exp (-1 / 2) * c * a ^ (n - 1) * b ^ (-((n : ℝ) - 1) / 2) ≤
      ∫ v, density d b u v ∂sphUnif n := by
  let := isProbabilityMeasure_sphUnif hn
  obtain ⟨hh, _, _, _, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hd
  have hb₀ : 0 < b := by linarith
  let r := a * (Real.sqrt b)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hsqrt : 1 ≤ Real.sqrt b := by simpa using Real.sqrt_le_sqrt hb
  have hra : r ≤ a := mul_le_of_le_one_right ha.le (inv_le_one_of_one_le₀ hsqrt)
  have hmass : c * r ^ (n - 1) ≤ (sphUnif n).real (ball u r) := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ c * r ^ (n - 1))]
      using ENNReal.toReal_mono (measure_ne_top _ _) (hcap u r hr (hra.trans ha₁))
  have he : ((Real.sqrt b)⁻¹) ^ (n - 1) = b ^ (-((n : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hb₀.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hb₀.le, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    congr 1
    ring
  have hrb : b * r ^ 2 = a ^ 2 := by
    dsimp [r]
    rw [mul_pow, inv_pow, Real.sq_sqrt hb₀.le]
    field_simp
  calc
    _ = Real.exp (-1 / 2) * c * r ^ (n - 1) := by
      simp only [r, mul_pow, he]
      ring
    _ ≤ (sphUnif n).real (ball u r) * Real.exp (-1 / 2) := by
      rw [mul_assoc, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)
    _ = ∫ _ in ball u r, Real.exp (-1 / 2) ∂sphUnif n := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ v in ball u r, density d b u v ∂sphUnif n := by
      refine integral_mono_ae (integrable_const _) (density_integrable hn d b u).integrableOn ?_
      filter_upwards [ae_restrict_mem (μ := sphUnif n) measurableSet_ball] with v hv
      have hv' : dist v u < r := hv
      have ht : dist v u ≤ a := hv'.le.trans hra
      have hsq : dist v u ^ 2 / 2 ≤ d.h * d.δ := by
        nlinarith [Real.sq_sqrt (mul_pos hh hδ).le, dist_nonneg (x := v) (y := u),
          Real.sqrt_nonneg (d.h * d.δ)]
      rw [density, penalty_zero d (mul_pos hh hδ) hsq, mul_zero, add_zero,
        d.noiseCut.one _ (ht.trans haν), mul_one, Real.exp_le_exp]
      have hsq' : dist v u ^ 2 ≤ r ^ 2 := by
        nlinarith [dist_nonneg (x := v) (y := u)]
      have hbs := mul_le_mul_of_nonneg_left hsq' hb₀.le
      rw [hrb] at hbs
      nlinarith
    _ ≤ _ := setIntegral_le_integral (density_integrable hn d b u)
      (.of_forall (density_nonneg d b u))

private theorem grid_noise_product {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b : ℝ)
    (q : Config g.X n) (hq : ∀ Y, g.mean φ q Y ≠ 0) (V : Config g.Y n) :
    g.noiseWeight φ d b q V =
      ∏ Y : g.Y, density d b (unitSpin (g.mean φ q Y) (hq Y)) (V Y) := by
  unfold Grid.noiseWeight Grid.Wzero Grid.Nzero density
  simp only [Finset.prod_mul_distrib, ← Real.exp_sum, Subtype.dist_eq, dist_eq_norm_sub,
    unitSpin, Grid.noiseChord]
  congr 1
  congr 1
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]

private theorem grid_noise_law {n : ℕ} (hn : 0 < n) (d : Tests) (b Z : ℝ) (hZ : 0 < Z)
    (hInt : ∀ u : Sph n, ∫ v, density d b u v ∂sphUnif n = Z)
    (g : Grid) (φ : ℝ → ℝ) (q : Config g.X n) (hq : ∀ Y, g.mean φ q Y ≠ 0) :
    Measurable (g.noiseWeight φ d b q) ∧
      (∫ V, g.noiseWeight φ d b q V ∂productUnif g.Y n) = Z ^ Fintype.card g.Y ∧
      IsProbabilityMeasure (g.noiseLaw φ d b q) := by
  let := isProbabilityMeasure_sphUnif hn
  let u (Y : g.Y) := unitSpin (g.mean φ q Y) (hq Y)
  have he : g.noiseWeight φ d b q = fun V => ∏ Y, density d b (u Y) (V Y) :=
    funext (grid_noise_product g φ d b q hq)
  have hcont : Continuous (g.noiseWeight φ d b q) := by
    rw [he]
    exact continuous_finsetProd _ fun Y _ =>
      (density_continuous d b (u Y)).comp (continuous_apply Y)
  have hi : Integrable (g.noiseWeight φ d b q) (productUnif g.Y n) := by
    unfold productUnif
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnon (V : Config g.Y n) : 0 ≤ g.noiseWeight φ d b q V := by
    rw [he]
    exact Finset.prod_nonneg fun Y _ => density_nonneg d b (u Y) (V Y)
  have hprod : (∫ V, g.noiseWeight φ d b q V ∂productUnif g.Y n) =
      Z ^ Fintype.card g.Y := by
    rw [he, productUnif, integral_fintype_prod_eq_prod]
    simp [hInt]
  refine ⟨hcont.measurable, hprod, ?_⟩
  let ν := (productUnif g.Y n).withDensity fun V => ENNReal.ofReal (g.noiseWeight φ d b q V)
  have hm : ν univ = ENNReal.ofReal (Z ^ Fintype.card g.Y) := by
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hnon), hprod]
  apply isProbabilityMeasure_iff.mpr
  change (normalize ν) univ = 1
  rw [normalize, Measure.smul_apply, smul_eq_mul, hm]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hZ _))
    ENNReal.ofReal_ne_top

end
end CompactTruncation

open CompactTruncation in
theorem CompactNoiseLaw.proof : CompactNoiseLaw.Stmt := by
  intro n hn d hd
  have hn₀ : 0 < n := by omega
  obtain ⟨c₀, C₀, hc₀, hC₀, hcap, _⟩ := Bg.SpherePolar.cap_bounds n hn₀
  obtain ⟨_, C, _, hC, hGauss⟩ := Bg.SpherePolarNormalizer.proof n hn₀
  have hh : 0 < d.h := hd.1
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hν : 0 < d.ν₀ := hd.2.2.2.2.2.2.1
  let a := min 1 (min d.ν₀ (Real.sqrt (d.h * d.δ)))
  have ha : 0 < a := lt_min (by norm_num) (lt_min hν (Real.sqrt_pos.2 (mul_pos hh hδ)))
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haν : a ≤ d.ν₀ := (min_le_right _ _).trans (min_le_left _ _)
  have has : a ≤ Real.sqrt (d.h * d.δ) := (min_le_right _ _).trans (min_le_right _ _)
  let c := Real.exp (-1 / 2) * c₀ * a ^ (n - 1)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, C, hc, hC, ?_⟩
  intro b hb
  let u₀ : Sph n := ⟨EuclideanSpace.single (⟨0, hn₀⟩ : Fin n) (1 : ℝ), by simp⟩
  let Z := ∫ v, density d b u₀ v ∂sphUnif n
  have hl : c * b ^ (-((n : ℝ) - 1) / 2) ≤ Z :=
    small_ball_lower hn₀ d hd ha ha₁ haν has hc₀ hcap b hb u₀
  have hu : Z ≤ C * b ^ (-((n : ℝ) - 1) / 2) := by
    refine (gaussian_upper hn₀ d hd b hb u₀).trans ?_
    simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using (hGauss b hb u₀).2
  have hZ : 0 < Z := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)) hl
  have he (u : Sph n) : (∫ v, density d b u v ∂sphUnif n) = Z :=
    density_integral_eq d b u u₀
  refine ⟨Z, hl, hu, hZ, ?_, grid_noise_law hn₀ d b Z hZ he⟩
  intro u
  simpa only [density, Subtype.dist_eq, dist_eq_norm_sub] using
    ⟨density_integrable hn₀ d b u, he u⟩

end SigmaModel


