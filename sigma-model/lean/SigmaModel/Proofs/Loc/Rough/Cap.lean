module

public import SigmaModel.Defs.Spins
import SigmaModel.Proofs.Bg.Sphere.Polar.Caps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Product cap and normalization bounds for `LocRoughMoment` (L2794–L2797). -/

public section

namespace SigmaModel.LocRough

open MeasureTheory
open scoped ENNReal

noncomputable def productCap {G : Type*} {n : ℕ} (v : Sph n) (b : ℝ) :
    Set (Config G n) :=
  Set.pi Set.univ fun _ => Metric.ball v (1 / (4 * b))

theorem measurableSet_productCap {G : Type*} [Fintype G] {n : ℕ} (v : Sph n) (b : ℝ) :
    MeasurableSet (productCap (G := G) v b) :=
  MeasurableSet.pi (Set.toFinite _).countable (fun _ _ => measurableSet_ball)

theorem productCap_chord {G : Type*} {n : ℕ} {v : Sph n} {b : ℝ}
    {q : Config G n} (hq : q ∈ productCap v b) (x y : G) :
    ‖(q x : Amb n) - q y‖ ≤ (2 * b)⁻¹ := by
  have hx := Metric.mem_ball.mp (hq x (Set.mem_univ x))
  have hy := Metric.mem_ball.mp (hq y (Set.mem_univ y))
  change dist (q x : Amb n) (v : Amb n) < 1 / (4 * b) at hx
  change dist (q y : Amb n) (v : Amb n) < 1 / (4 * b) at hy
  rw [← dist_eq_norm]
  refine (dist_triangle_right _ _ (v : Amb n)).trans ?_
  rw [show (2 * b)⁻¹ = 1 / (4 * b) + 1 / (4 * b) by ring]
  exact add_le_add hx.le hy.le


theorem productCap_mass (n : ℕ) (hn : 0 < n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {G : Type} [Fintype G] (v : Sph n) (b : ℝ), 1 ≤ Real.log b →
      1 ≤ b → Real.exp (-D * Fintype.card G * Real.log b) ≤
        (productUnif G n).real (productCap v b) := by
  obtain ⟨c, _, hc, _, hcap, _⟩ := Bg.SpherePolar.cap_bounds n hn
  let d := n - 1
  let l := Real.log (c / (4 : ℝ) ^ d)
  refine ⟨|l| + d, by positivity, ?_⟩
  intro G _ v b hlog hb
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let p := c / (4 * b) ^ d
  have hp : 0 < p := by dsimp [p]; positivity
  have hpow : c * (1 / (4 * b)) ^ d = p := by
    dsimp [p]
    rw [div_pow, one_pow, mul_one_div]
  have hs : p ≤ (sphUnif n).real (Metric.ball v (1 / (4 * b))) := by
    have h := hcap v (1 / (4 * b)) (by positivity) (by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith)
    rw [hpow] at h
    simpa only [ENNReal.toReal_ofReal hp.le, measureReal_def] using
      ENNReal.toReal_mono (measure_ne_top _ _) h
  have hlogp : Real.log p = l - d * Real.log b := by
    have hp' : p = (c / (4 : ℝ) ^ d) / b ^ d := by
      dsimp [p]
      rw [mul_pow, div_div]
    rw [hp', Real.log_div (by positivity) (by positivity), Real.log_pow]
  have hpoint : Real.exp (-(|l| + d) * Real.log b) ≤ p := by
    rw [← Real.exp_log hp, Real.exp_le_exp, hlogp]
    have hm := mul_le_mul_of_nonneg_left hlog (abs_nonneg l)
    linarith [neg_abs_le l]
  have hmass : (productUnif G n).real (productCap v b) =
      ((sphUnif n).real (Metric.ball v (1 / (4 * b)))) ^ Fintype.card G := by
    simp [MeasureTheory.measureReal_def, productUnif, productCap, Measure.pi_pi]
  rw [hmass, show -(|l| + (d : ℝ)) * Fintype.card G * Real.log b =
    Fintype.card G * (-(|l| + (d : ℝ)) * Real.log b) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (hpoint.trans hs) _


private theorem integral_density_mul {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {d : Ω → ℝ} (hd : Measurable d) (hpos : ∀ q, 0 ≤ d q) (F : Ω → ℝ) :
    (∫ q, F q ∂ρ.withDensity (fun q => ENNReal.ofReal (d q))) = ∫ q, F q * d q ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  congr 1
  funext q
  rw [ENNReal.toReal_ofReal (hpos q), smul_eq_mul, mul_comm]

theorem moment_le_of_cap {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {d : Ω → ℝ} (hd : Measurable d) (hdi : Integrable d ρ)
    (hpos : ∀ q, 0 ≤ d q)
    [IsProbabilityMeasure (ρ.withDensity fun q => ENNReal.ofReal (d q))]
    {A : Set Ω} (hA : MeasurableSet A) {m t a B : ℝ} (hm : Real.exp (-m) ≤ ρ.real A)
    {F : Ω → ℝ} (hF : ∀ q, 0 ≤ F q)
    (hlo : ∀ q ∈ A, t * Real.exp (-a) ≤ d q)
    (hhi : ∀ q, F q * d q ≤ t * Real.exp B) (ht : 0 ≤ t) :
    (∫ q, F q ∂ρ.withDensity (fun q => ENNReal.ofReal (d q))) ≤ Real.exp (a + m + B) := by
  have hdint : (∫ q, d q ∂ρ) = 1 := by
    simpa using (integral_density_mul (ρ := ρ) hd hpos (fun _ => (1 : ℝ))).symm
  have hl : (t * Real.exp (-a)) * ρ.real A ≤ 1 := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hA, ← hdint]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => ?_) hdi
      (Filter.Eventually.of_forall fun q => ?_)
    · exact Set.indicator_nonneg (fun _ _ => mul_nonneg ht (Real.exp_pos _).le) _
    · by_cases hq : q ∈ A
      · rw [Set.indicator_of_mem hq]
        exact hlo q hq
      · rw [Set.indicator_of_notMem hq]
        exact hpos q
  have hcoef : t ≤ Real.exp (a + m) := by
    have h : t * Real.exp (-(a + m)) ≤ 1 := calc
      _ = (t * Real.exp (-a)) * Real.exp (-m) := by
        rw [neg_add, Real.exp_add, mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans hl
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
    exact h
  rw [integral_density_mul hd hpos]
  calc
    _ ≤ ∫ _ : Ω, t * Real.exp B ∂ρ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => mul_nonneg (hF q) (hpos q))
        (integrable_const _) (Filter.Eventually.of_forall hhi)
    _ = t * Real.exp B := by simp
    _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le

end SigmaModel.LocRough
