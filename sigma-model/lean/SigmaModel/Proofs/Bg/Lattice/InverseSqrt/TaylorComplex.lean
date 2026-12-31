module

public import SigmaModel.Statements.Bg.Lattice.InverseSqrtPolynomial
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Complex extensions for LiftTaylorTails and LiftTaylorEvaluation
The disk of analyticity for the three Gaussian evolution functions at L3952–L3956.
-/

public section

open Complex Filter Metric Set
open scoped Topology NNReal

namespace SigmaModel.Bg.LiftTaylor

noncomputable def heatExp (t : ℝ) (z : ℂ) : ℂ := Complex.exp (-(t : ℂ) * z)

private noncomputable def heatNumerator (t : ℝ) (z : ℂ) : ℂ :=
  1 - Complex.exp (-2 * (t : ℂ) * z)

noncomputable def heatRoot (t : ℝ) (z : ℂ) : ℂ :=
  if t = 0 then 0 else heatNumerator t z ^ (↑(1 / 2 : ℝ) : ℂ) / z ^ (↑(1 / 2 : ℝ) : ℂ)

theorem heatExp_differentiable (t : ℝ) : Differentiable ℂ (heatExp t) := by
  unfold heatExp
  fun_prop

theorem heatRoot_differentiableAt {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (heatRoot t) z := by
  rcases ht.eq_or_lt with rfl | ht
  · have hz0 : heatRoot 0 = fun _ => 0 := by ext w; simp [heatRoot]
    rw [hz0]
    exact differentiableAt_const _
  have hform : heatRoot t = fun w =>
      heatNumerator t w ^ (↑(1 / 2 : ℝ) : ℂ) / w ^ (↑(1 / 2 : ℝ) : ℂ) := by
    ext w
    simp [heatRoot, ht.ne']
  rw [hform]
  have hn : 0 < (heatNumerator t z).re := by
    have hm : (-2 * (t : ℂ) * z).re = -2 * t * z.re := by simp [Complex.mul_re, Complex.mul_im]
    have he : ‖Complex.exp (-2 * (t : ℂ) * z)‖ < 1 := by
      rw [Complex.norm_exp, hm, Real.exp_lt_one_iff]
      nlinarith only [mul_pos ht hz]
    have he' := (Complex.abs_re_le_norm _).trans_lt he
    simp only [heatNumerator, Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((le_abs_self _).trans_lt he')
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  refine (DifferentiableAt.cpow_const (by unfold heatNumerator; fun_prop) ?_).div
    (differentiableAt_id.cpow_const ?_) (Complex.cpow_ne_zero_iff.mpr (Or.inl hz'))
  · exact Or.inl hn
  · exact Or.inl hz

theorem heatExp_ofReal (t x : ℝ) :
    heatExp t x = (Real.exp (-t * x) : ℝ) := by
  simp [heatExp, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

theorem heatRoot_ofReal {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    heatRoot t x = (liftHeatRoot t x : ℝ) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [heatRoot, liftHeatRoot]
  rw [heatRoot, ite_eq_right ht.ne']
  have hn : 0 ≤ 1 - Real.exp (-2 * t * x) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    nlinarith only [mul_nonneg ht.le hx.le]
  have he : heatNumerator t x = (1 - Real.exp (-2 * t * x) : ℝ) := by
    push_cast
    simp [heatNumerator]
  rw [he, ← Complex.ofReal_cpow hn, ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_div,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_div hn]
  rfl

theorem re_ge_of_closedBall {m S : ℝ} {z : ℂ} (hz : z ∈ closedBall (m : ℂ) S) :
    m - S ≤ z.re := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h := (abs_le.mp ((Complex.abs_re_le_norm (z - m)).trans hz)).1
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  linarith only [h]

theorem heatExp_norm_le {t b : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : b ≤ z.re) :
    ‖heatExp t z‖ ≤ Real.exp (-b * t) := by
  rw [heatExp, Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  nlinarith only [mul_nonneg ht (sub_nonneg.mpr hz)]

private theorem heatNumerator_norm_bounds {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖heatNumerator t z‖ ≤ 2 ∧ ‖heatNumerator t z‖ ≤ 4 * t * ‖z‖ := by
  let w := -2 * (t : ℂ) * z
  have hw : w.re = -2 * t * z.re := by simp [w, Complex.mul_re, Complex.mul_im]
  have hexp : ‖Complex.exp w‖ ≤ 1 := by
    rw [Complex.norm_exp, hw, Real.exp_le_one_iff]
    nlinarith only [mul_nonneg ht hz]
  have htwo : ‖heatNumerator t z‖ ≤ 2 := calc
    _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp w‖ := norm_sub_le _ _
    _ ≤ 2 := by simp only [norm_one]; linarith only [hexp]
  refine ⟨htwo, ?_⟩
  have hwNorm : ‖w‖ = 2 * t * ‖z‖ := by
    simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hb : ‖heatNumerator t z‖ ≤ 2 * ‖w‖ := by
    by_cases h : ‖w‖ ≤ 1
    · rw [heatNumerator, norm_sub_rev]
      exact Complex.norm_exp_sub_one_le h
    · exact htwo.trans (by linarith only [lt_of_not_ge h])
  rw [hwNorm] at hb
  linarith only [hb]

theorem heatRoot_norm_le {t b : ℝ} (ht : 0 ≤ t) (hb : 0 < b) {z : ℂ} (hz : b ≤ z.re) :
    ‖heatRoot t z‖ ≤ max 2 (Real.sqrt (2 / b)) * min (Real.sqrt t) 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [heatRoot]
  have hzNorm : b ≤ ‖z‖ := hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  have hn := heatNumerator_norm_bounds ht.le ((hb.trans_le hz).le)
  have hnorm : ‖heatRoot t z‖ = Real.sqrt (‖heatNumerator t z‖ / ‖z‖) := by
    simp only [heatRoot, ite_eq_right ht.ne', norm_div, Complex.norm_cpow_real,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (norm_nonneg _)]
  rw [hnorm, mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · calc
      _ ≤ Real.sqrt (4 * t) := Real.sqrt_le_sqrt
        ((div_le_iff₀ (hb.trans_le hzNorm)).2 hn.2)
      _ = 2 * Real.sqrt t := by
        have h4 : Real.sqrt 4 = 2 := by
          simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
            Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · rw [mul_one]
    exact (Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right hn.1 (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) hb hzNorm))).trans (le_max_right _ _)

private theorem iteratedDeriv_ofReal {m S : ℝ} (hm : 0 < m) (hS : 0 < S)
    {F : ℂ → ℂ} {f : ℝ → ℝ} (hF : DifferentiableOn ℂ F (closedBall (m : ℂ) S))
    (hf : ∀ x : ℝ, 0 < x → (F x).re = f x) (k : ℕ) :
    iteratedDeriv k f m = (iteratedDeriv k F (m : ℂ)).re := by
  let R : ℝ≥0 := ⟨S, hS.le⟩
  have hp := (show DifferentiableOn ℂ F (closedBall (m : ℂ) (R : ℝ)) from hF)
    |>.hasFPowerSeriesOnBall (show 0 < R from hS)
  have hp' := Complex.reCLM.comp_hasFPowerSeriesOnBall
    ((hp.restrictScalars (𝕜 := ℝ)).compContinuousLinearMap (u := Complex.ofRealCLM))
  have hagree : (fun x : ℝ => (F x).re) =ᶠ[𝓝 m] f := by
    filter_upwards [Ioi_mem_nhds hm] with x hx
    exact hf x hx
  rw [← hagree.iteratedDeriv_eq k, iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_eq_iteratedFDeriv]
  change (iteratedFDeriv ℝ k (Complex.reCLM ∘ F ∘ Complex.ofRealCLM) m
    (fun _ => 1)) = _
  rw [hp'.iteratedFDeriv_eq_sum_of_completeSpace, hp.iteratedFDeriv_eq_sum_of_completeSpace]
  change (∑ σ : Equiv.Perm (Fin k), _) = Complex.reCLM (∑ σ : Equiv.Perm (Fin k), _)
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem coefficient_bound {m S M : ℝ} (hm : 0 < m) (hS : 0 < S)
    {F : ℂ → ℂ} {f : ℝ → ℝ} (hF : DifferentiableOn ℂ F (closedBall (m : ℂ) S))
    (hf : ∀ x : ℝ, 0 < x → (F x).re = f x)
    (hM : ∀ z ∈ sphere (m : ℂ) S, ‖F z‖ ≤ M) (k : ℕ) :
    |liftTaylorCoeff f m k| ≤ M / S ^ k := by
  have hcl : DiffContOnCl ℂ F (ball (m : ℂ) S) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ hS.ne']
  have hk := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hS hcl hM
  rw [liftTaylorCoeff, iteratedDeriv_ofReal hm hS hF hf, abs_div,
    show |(k.factorial : ℝ)| = k.factorial from abs_of_nonneg (Nat.cast_nonneg _),
    div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
  exact (Complex.abs_re_le_norm _).trans (hk.trans_eq (by ring))

theorem hasSum_of_extension {m S x : ℝ} (hm : 0 < m) (hx : 0 < x) (hS : 0 < S)
    (hd : |x - m| < S)
    {F : ℂ → ℂ} {f : ℝ → ℝ} (hF : DifferentiableOn ℂ F (closedBall (m : ℂ) S))
    (hf : ∀ x : ℝ, 0 < x → (F x).re = f x) :
    HasSum (fun k : ℕ => liftTaylorCoeff f m k * (x - m) ^ k) (f x) := by
  have hx' : (x : ℂ) ∈ ball (m : ℂ) S := by
    simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hd
  have hs := Complex.hasSum_taylorSeries_on_ball (hF.mono ball_subset_closedBall) hx'
  have hs' := Complex.reCLM.hasSum hs
  rw [Complex.reCLM_apply, hf x hx] at hs'
  convert hs' using 1
  ext k
  rw [liftTaylorCoeff, iteratedDeriv_ofReal hm hS hF hf]
  simp only [Complex.reCLM_apply, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

end SigmaModel.Bg.LiftTaylor
