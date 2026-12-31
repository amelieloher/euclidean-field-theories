module

public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.Foundations.Fnd.Walk.Torus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Gaussian upper bound for the lattice walk

Fourier inversion with an exponential tilt yields the heat kernel bound
used at paper line 710. The tilt supplies the spatial Gaussian while the
absolute Fourier multiplier supplies the time prefactor.
-/

namespace Phi44.Proofs

open MeasureTheory Set Real
open scoped ENNReal

private abbrev WalkMomentum := Fin 4 → ℝ

private noncomputable def walkShift (t p : WalkMomentum) (i : Fin 4) : ℂ :=
  (t i : ℂ) + (p i : ℂ) * Complex.I

private noncomputable def walkPhase (t p : WalkMomentum) (x : Site) : ℂ :=
  Complex.exp (-∑ i, walkShift t p i * (x i : ℂ))

private noncomputable def walkMultiplier (t p : WalkMomentum) : ℂ :=
  (1 / 4 : ℂ) * ∑ i, Complex.cosh (walkShift t p i)

private noncomputable def walkFourierIntegrand (j : ℕ) (x : Site) (t p : WalkMomentum) : ℂ :=
  walkMultiplier t p ^ j * walkPhase t p x

private theorem walkFourierIntegrand_continuous (j : ℕ) (x : Site) (t : WalkMomentum) :
    Continuous (walkFourierIntegrand j x t) := by
  unfold walkFourierIntegrand walkMultiplier walkPhase walkShift
  fun_prop

private theorem walkFourierIntegrand_integrable (j : ℕ) (x : Site) (t : WalkMomentum) :
    IntegrableOn (walkFourierIntegrand j x t) brillouinZone :=
  (walkFourierIntegrand_continuous j x t).continuousOn.integrableOn_compact isCompact_Icc

private theorem walkPhase_add (t p : WalkMomentum) (x y : Site) :
    walkPhase t p (x + y) = walkPhase t p x * walkPhase t p y := by
  unfold walkPhase
  rw [← Complex.exp_add, ← neg_add, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.add_apply, Int.cast_add, mul_add]

private theorem walkPhase_unit (t p : WalkMomentum) (k : Fin 4) (ε : ℤ) :
    walkPhase t p (ε • unitVec k) = Complex.exp (-(walkShift t p k * (ε : ℂ))) := by
  unfold walkPhase
  rw [Finset.sum_eq_single k]
  · simp [unitVec]
  · intro i _ hi
    simp [unitVec, Pi.single_eq_of_ne hi]
  · simp

private theorem walk_character_integral (n : ℤ) (t : ℝ) :
    (∫ p in Icc (-π) π, Complex.exp (-((t + (p : ℂ) * Complex.I) * (n : ℂ)))) =
      if n = 0 then (2 * π : ℂ) else 0 := by
  rw [← Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hn : n = 0
  · subst n
    simp
    ring
  · have hc : -(n : ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn)) Complex.I_ne_zero
    have hsplit (p : ℝ) :
        -((t + (p : ℂ) * Complex.I) * (n : ℂ)) =
         -(t : ℂ) * n + (-(n : ℂ) * Complex.I) * p := by ring
    simp_rw [hsplit, Complex.exp_add]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, ite_eq_right hn]
    have htop : (-(n : ℂ) * Complex.I) * (π : ℂ) =
        -(((n : ℝ) * π : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hbot : (-(n : ℂ) * Complex.I) * ((-π : ℝ) : ℂ) =
        (((n : ℝ) * π : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [htop, hbot, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin, Real.sin_int_mul_pi]
    simp

private theorem walkFourier_zero (x : Site) (t : WalkMomentum) :
    (2 * (π : ℂ))⁻¹ ^ 4 * (∫ p in brillouinZone, walkFourierIntegrand 0 x t p) =
      (randomWalkKernel 0 x : ℂ) := by
  have hp (p : WalkMomentum) : walkFourierIntegrand 0 x t p =
      ∏ i, Complex.exp (-(walkShift t p i * (x i : ℂ))) := by
    rw [walkFourierIntegrand, pow_zero, one_mul, walkPhase, ← Finset.sum_neg_distrib,
      Complex.exp_sum]
  simp_rw [hp]
  change _ * (∫ p : WalkMomentum, (∏ i, Complex.exp (-(((t i : ℂ) + (p i : ℂ) * Complex.I) * (x i : ℂ))))
      ∂(Measure.pi fun _ : Fin 4 => volume).restrict (Icc (fun _ => -π) (fun _ => π))) = _
  rw [← pi_univ_Icc, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin 4) (q : ℝ) =>
      Complex.exp (-(((t i : ℂ) + (q : ℂ) * Complex.I) * (x i : ℂ))))]
  simp_rw [walk_character_integral]
  by_cases hx : x = 0
  · subst x
    simp [randomWalkKernel_zero, ← mul_pow]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  · have h : ∃ k, x k ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨k, hk⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk),
      randomWalkKernel_zero, ite_eq_right hx, Complex.ofReal_zero, mul_zero]

private theorem walkFourier_succ_integrand (j : ℕ) (x : Site) (t p : WalkMomentum) :
    walkFourierIntegrand (j + 1) x t p = (1 / 8 : ℂ) *
      ∑ k, (walkFourierIntegrand j (x + unitVec k) t p +
        walkFourierIntegrand j (x - unitVec k) t p) := by
  have hp (k : Fin 4) : walkPhase t p (unitVec k) = Complex.exp (-(walkShift t p k)) := by
    simpa using walkPhase_unit t p k 1
  have hm (k : Fin 4) : walkPhase t p (-unitVec k) = Complex.exp (walkShift t p k) := by
    simpa using walkPhase_unit t p k (-1)
  simp_rw [walkFourierIntegrand, pow_succ, sub_eq_add_neg, walkPhase_add, hp, hm]
  rw [show (walkMultiplier t p ^ j * walkMultiplier t p) * walkPhase t p x =
    (walkMultiplier t p ^ j * walkPhase t p x) * walkMultiplier t p by ring]
  simp only [← mul_assoc]
  let f := walkMultiplier t p ^ j * walkPhase t p x
  change f * walkMultiplier t p = (1 / 8 : ℂ) * ∑ i,
    (f * Complex.exp (-(walkShift t p i)) + f * Complex.exp (walkShift t p i))
  conv_lhs => arg 2; rw [walkMultiplier]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.cosh]
  ring

private theorem walkFourier (j : ℕ) (x : Site) (t : WalkMomentum) :
    (2 * (π : ℂ))⁻¹ ^ 4 * (∫ p in brillouinZone, walkFourierIntegrand j x t p) =
      (randomWalkKernel j x : ℂ) := by
  induction j generalizing x with
  | zero => exact walkFourier_zero x t
  | succ j ih =>
    simp_rw [walkFourier_succ_integrand j x t]
    rw [integral_const_mul, integral_finsetSum]
    · simp only [randomWalkKernel, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_add]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_add (walkFourierIntegrand_integrable j _ _) (walkFourierIntegrand_integrable j _ _),
        mul_add, ih, ih]
    · intro k _
      exact (walkFourierIntegrand_integrable j _ _).add (walkFourierIntegrand_integrable j _ _)

private theorem walk_cosh_norm_sq (t p : ℝ) :
    ‖Complex.cosh ((t : ℂ) + (p : ℂ) * Complex.I)‖ ^ 2 = cosh t ^ 2 - sin p ^ 2 := by
  rw [Complex.sq_norm, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp only [← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_sin, ← Complex.ofReal_mul, ← mul_assoc, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
  have h := Real.cos_sq_add_sin_sq p
  have hc := Real.cosh_sq_sub_sinh_sq t
  calc
    _ = cosh t ^ 2 * (cos p ^ 2 + sin p ^ 2) -
        (cosh t ^ 2 - sinh t ^ 2) * sin p ^ 2 := by ring
    _ = _ := by rw [h, hc]; ring

private theorem walk_cosh_bound {r t : ℝ} (hr : |t| ≤ r) (hr₁ : r ≤ 1) (p : ℝ) :
    ‖Complex.cosh ((t : ℂ) + (p : ℂ) * Complex.I)‖ ≤
      exp (r ^ 2 / 2) * (1 - sin p ^ 2 / 8) := by
  let E := exp (r ^ 2 / 2)
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans hr
  have hE : E ^ 2 ≤ 4 := by
    have hr₂ : r ^ 2 ≤ 1 := by
      simpa using (sq_le_sq.mpr (show |r| ≤ |(1 : ℝ)| by simpa [abs_of_nonneg hr₀] using hr₁))
    calc
      E ^ 2 = exp (r ^ 2) := by
        dsimp only [E]
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      _ ≤ exp 1 := exp_le_exp.mpr hr₂
      _ ≤ 4 := exp_one_lt_three.le.trans (by norm_num)
  have hs := sin_sq_le_one p
  have hfac : 0 ≤ 1 - sin p ^ 2 / 8 := by linarith only [hs]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg (exp_pos _).le hfac)
  rw [walk_cosh_norm_sq t p]
  have hcosh : cosh t ^ 2 ≤ E ^ 2 := by
    apply pow_le_pow_left₀ (cosh_pos _).le _ 2
    exact (cosh_le_exp_half_sq t).trans
      (exp_le_exp.mpr (div_le_div_of_nonneg_right
        (sq_le_sq.mpr (by rwa [abs_of_nonneg hr₀])) (by norm_num)))
  change _ ≤ (E * _) ^ 2
  calc
    _ ≤ E ^ 2 - sin p ^ 2 := sub_le_sub_right hcosh _
    _ ≤ E ^ 2 * (1 - sin p ^ 2 / 4) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hE) (sq_nonneg (sin p))]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (sin p ^ 2 / 8)]) (sq_nonneg E)

private theorem walkMultiplier_bound {r : ℝ} (hr₁ : r ≤ 1) {t : WalkMomentum}
    (ht : ∀ i, |t i| ≤ r) (p : WalkMomentum) :
    ‖walkMultiplier t p‖ ≤ exp (r ^ 2 / 2) * exp (-(∑ i, sin (p i) ^ 2) / 32) := by
  rw [walkMultiplier, norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  calc
    _ ≤ (1 / 4) * ∑ i, exp (r ^ 2 / 2) * (1 - sin (p i) ^ 2 / 8) := by
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        walk_cosh_bound (ht i) hr₁ (p i))
    _ = exp (r ^ 2 / 2) * (1 - (∑ i, sin (p i) ^ 2) / 32) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      simpa only [neg_div, add_comm, sub_eq_add_neg] using
        (add_one_le_exp (-(∑ i, sin (p i) ^ 2) / 32))

private theorem walkPhase_norm (t p : WalkMomentum) (x : Site) :
    ‖walkPhase t p x‖ = exp (-(∑ i, t i * (x i : ℝ))) := by
  rw [walkPhase, Complex.norm_exp, Complex.neg_re]
  congr 2
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [walkShift, Complex.mul_re]

private noncomputable def walkSineProfile (m : ℝ) (p : ℝ) : ℝ :=
  exp (-(m / 32) * sin p ^ 2)

private theorem walkSineProfile_continuous (m : ℝ) : Continuous (walkSineProfile m) := by
  unfold walkSineProfile
  fun_prop

private theorem walkSineProfile_integral {m : ℝ} (hm : 0 < m) :
    (∫ p in Icc (-π) π, walkSineProfile m p) ≤ 2 * √(128 * π) / √m := by
  let f := walkSineProfile m
  have hc := walkSineProfile_continuous m
  have hper : Function.Periodic f π := by
    intro x
    simp [f, walkSineProfile, sin_add_pi]
  have hi :
      (∫ p in Icc (-π) π, f p) = 2 * ∫ p in Icc (-(π / 2)) (π / 2), f p := by
    simp_rw [← Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc]
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _ : IntervalIntegrable f volume (-π) 0)
        (hc.intervalIntegrable _ _ : IntervalIntegrable f volume 0 π)]
    have h₁ := hper.intervalIntegral_add_eq (-π) (-(π / 2))
    have h₂ := hper.intervalIntegral_add_eq 0 (-(π / 2))
    rw [neg_add_cancel, show -(π / 2) + π = π / 2 by ring] at h₁
    rw [zero_add, show -(π / 2) + π = π / 2 by ring] at h₂
    rw [h₁, h₂]
    ring
  let g (p : ℝ) := exp (-(m / 128) * p ^ 2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by positivity)
  have hfg (p : ℝ) (hp : p ∈ Icc (-(π / 2)) (π / 2)) : f p ≤ g p := by
    have hs : |p| / 2 ≤ |sin p| := by
      have hh := mul_abs_le_abs_sin (abs_le.mpr hp)
      have ha : 1 / 2 ≤ 2 / π := by
        rw [le_div_iff₀ pi_pos]
        linarith only [pi_le_four]
      exact (by linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg p), hh])
    have hs' : p ^ 2 / 4 ≤ sin p ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ |p| / 2) hs 2
      rw [div_pow, sq_abs, sq_abs] at this
      norm_num at this ⊢
      exact this
    apply exp_le_exp.mpr
    nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr hs')]
  rw [hi]
  calc
    _ ≤ 2 * ∫ p in Icc (-(π / 2)) (π / 2), g p := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact setIntegral_mono_on (hc.continuousOn.integrableOn_compact isCompact_Icc)
        hg.integrableOn measurableSet_Icc hfg
    _ ≤ 2 * ∫ p, g p := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact setIntegral_le_integral hg (Filter.Eventually.of_forall fun _ => exp_nonneg _)
    _ = _ := by
      rw [show (∫ p, g p) = √(π / (m / 128)) from integral_gaussian _,
        show π / (m / 128) = (128 * π) / m by ring, Real.sqrt_div (by positivity)]
      ring

private theorem walkFourierIntegrand_bound (j : ℕ) (x : Site) {r : ℝ} (hr : r ≤ 1)
    {t : WalkMomentum} (ht : ∀ i, |t i| ≤ r) (p : WalkMomentum) :
    ‖walkFourierIntegrand j x t p‖ ≤
      exp (j * r ^ 2 / 2 - ∑ i, t i * (x i : ℝ)) *
        ∏ i, walkSineProfile j (p i) := by
  rw [walkFourierIntegrand, norm_mul, norm_pow, walkPhase_norm]
  calc
    _ ≤ (exp (r ^ 2 / 2) * exp (-(∑ i, sin (p i) ^ 2) / 32)) ^ j *
        exp (-(∑ i, t i * (x i : ℝ))) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (walkMultiplier_bound hr ht p) j)
        (exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_right_comm, ← exp_add]
      congr 1
      · congr 1
        ring
      · simp only [walkSineProfile]
        rw [← exp_sum, ← Finset.mul_sum]
        congr 1
        ring

private noncomputable def walkGaussianConstant : ℝ :=
  (2 * π)⁻¹ ^ 4 * (2 * √(128 * π)) ^ 4

private theorem walk_tilted_bound (j : ℕ) (hj : 0 < j) (x : Site) {r : ℝ} (hr : r ≤ 1)
    {t : WalkMomentum} (ht : ∀ i, |t i| ≤ r) :
    randomWalkKernel j x ≤ walkGaussianConstant / (j : ℝ) ^ 2 *
      exp (j * r ^ 2 / 2 - ∑ i, t i * (x i : ℝ)) := by
  let F (p : WalkMomentum) := ∏ i, walkSineProfile j (p i)
  let A := exp (j * r ^ 2 / 2 - ∑ i, t i * (x i : ℝ))
  have hF : IntegrableOn F brillouinZone := by
    apply ContinuousOn.integrableOn_compact (μ := volume) isCompact_Icc
    apply Continuous.continuousOn
    exact continuous_finsetProd _ fun i _ =>
      (walkSineProfile_continuous j).comp (continuous_apply i)
  have heq : (∫ p in brillouinZone, F p) = (∫ p in Icc (-π) π, walkSineProfile j p) ^ 4 := by
    change (∫ p, F p ∂(Measure.pi fun _ : Fin 4 => volume).restrict
      (Icc (fun _ => -π) (fun _ => π))) = _
    rw [← pi_univ_Icc, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_pow (ι := Fin 4) _
  have hI : (∫ p in brillouinZone, F p) ≤ (2 * √(128 * π)) ^ 4 / (j : ℝ) ^ 2 := by
    rw [heq]
    have hpos : 0 ≤ ∫ p in Icc (-π) π, walkSineProfile j p :=
      setIntegral_nonneg measurableSet_Icc (fun p _ => exp_nonneg _)
    calc
      _ ≤ (2 * √(128 * π) / √(j : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hpos (walkSineProfile_integral (by exact_mod_cast hj)) 4
      _ = _ := by
        rw [div_pow, show √(j : ℝ) ^ 4 = (√(j : ℝ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (Nat.cast_nonneg j)]
  have hnormC : ‖(2 * (π : ℂ))⁻¹ ^ 4‖ = (2 * π)⁻¹ ^ 4 := by
    simp [abs_of_nonneg pi_pos.le]
  have h := congrArg norm (walkFourier j x t)
  rw [norm_mul, hnormC, Complex.norm_real,
    Real.norm_of_nonneg (randomWalkKernel_nonneg j x)] at h
  have hnorm : ‖∫ p in brillouinZone, walkFourierIntegrand j x t p‖ ≤
      A * ∫ p in brillouinZone, F p := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hF.const_mul A)
      (Filter.Eventually.of_forall (walkFourierIntegrand_bound j x hr ht))
  calc
    _ = (2 * π)⁻¹ ^ 4 * ‖∫ p in brillouinZone, walkFourierIntegrand j x t p‖ := h.symm
    _ ≤ (2 * π)⁻¹ ^ 4 * (A * ∫ p in brillouinZone, F p) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ (2 * π)⁻¹ ^ 4 * (A * ((2 * √(128 * π)) ^ 4 / (j : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (exp_nonneg _)) (by positivity)
    _ = _ := by dsimp only [walkGaussianConstant, A]; ring

/-- The uniform Gaussian upper bound at paper line 710. -/
public theorem randomWalkKernelGaussianBound : RandomWalkKernel.gaussianBound.Stmt := by
  classical
  let C := max 8 walkGaussianConstant
  have hC₈ : 8 ≤ C := le_max_left _ _
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 8).trans_le hC₈
  refine ⟨C, hC, fun j x hj => ?_⟩
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
  by_cases hx : x ∈ box j
  · obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun i => |(x i : ℝ)|) Finset.univ_nonempty
    let a : ℝ := x k
    let t : WalkMomentum := Pi.single k (a / j)
    let r : ℝ := |a| / j
    have hr : r ≤ 1 := by
      rw [div_le_one hj₀]
      have h := (Fintype.mem_piFinset.mp hx k)
      rw [Finset.mem_Icc] at h
      dsimp only [a]
      exact abs_le.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have ht (i : Fin 4) : |t i| ≤ r := by
      by_cases hi : i = k
      · subst i
        simp [t, r, abs_div, abs_of_pos hj₀]
      · simpa [t, Pi.single_eq_of_ne hi, r] using (show 0 ≤ |a| / (j : ℝ) by positivity)
    have hsum : ∑ i, t i * (x i : ℝ) = (a / j) * a := by
      rw [Finset.sum_eq_single k]
      · simp [t, a]
      · intro i _ hi
        simp [t, Pi.single_eq_of_ne hi]
      · simp
    have hexp : (j : ℝ) * r ^ 2 / 2 - ∑ i, t i * (x i : ℝ) = -(a ^ 2 / (2 * j)) := by
      rw [hsum]
      dsimp only [r]
      rw [div_pow, sq_abs]
      field_simp [hj₀.ne']
      ring
    have hn : siteNorm x ^ 2 ≤ 4 * a ^ 2 := by
      rw [siteNorm, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      calc
        _ ≤ ∑ _ : Fin 4, a ^ 2 := Finset.sum_le_sum fun i _ => sq_le_sq.mpr (hk i (by simp))
        _ = _ := by simp
    have hratio : siteNorm x ^ 2 / (C * j) ≤ a ^ 2 / (2 * j) := by
      calc
        _ ≤ siteNorm x ^ 2 / (8 * j) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_right hC₈ hj₀.le)
        _ ≤ 4 * a ^ 2 / (8 * j) := div_le_div_of_nonneg_right hn (by positivity)
        _ = _ := by ring
    have hwalk := walk_tilted_bound j (by omega) x hr ht
    rw [hexp] at hwalk
    apply hwalk.trans
    exact mul_le_mul (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      (exp_le_exp.mpr (neg_le_neg hratio)) (exp_nonneg _) (by positivity)
  · rw [walk_eq_zero_outside_box j x hx]
    positivity

end Phi44.Proofs
