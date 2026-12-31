module

public import SigmaModel.Statements.Range.Bonds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier moments for RelaxBondLatticeLimit, P2:L6434–6437

The coefficients of the exponential series obey the nearest-neighbour recursion.
-/

public section

namespace SigmaModel.RelaxBondLatticeLimit

open MeasureTheory Set Real intervalIntegral

noncomputable section

@[expose] def mean (f : ℝ → ℝ) : ℝ := (∫ x in -π..π, f x) / (2 * π)

private theorem mean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  simp [mean, add_div]

private theorem mean_mul (c : ℝ) (f : ℝ → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  simp [mean, intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem mean_abs_le (f : ℝ → ℝ) (B : ℝ) (h : ∀ x, |f x| ≤ B) :
    |mean f| ≤ B := by
  rw [mean, abs_div, abs_of_pos (by positivity : 0 < 2 * π), div_le_iff₀ (by positivity)]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -π) (b := π) (f := f) (C := B) (fun x _ => by simpa using h x)
  simpa [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    using hn

/-- Normalized iterated Fourier integration over the two momentum angles. -/
@[expose] def angularMean (f : ℝ × ℝ → ℝ) : ℝ :=
  mean fun x => mean fun y => f (x, y)

private theorem continuous_inner {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x => mean fun y => f (x, y)) := by
  unfold mean
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hf

theorem angularMean_add {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun x => f x + g x) = angularMean f + angularMean g := by
  unfold angularMean
  have h (x : ℝ) : mean (fun y => f (x, y) + g (x, y)) =
      mean (fun y => f (x, y)) + mean (fun y => g (x, y)) :=
    mean_add (hf.comp (continuous_const.prodMk continuous_id))
      (hg.comp (continuous_const.prodMk continuous_id))
  simp_rw [h]
  exact mean_add (continuous_inner hf) (continuous_inner hg)

theorem angularMean_mul (c : ℝ) (f : ℝ × ℝ → ℝ) :
    angularMean (fun x => c * f x) = c * angularMean f := by
  unfold angularMean
  simp_rw [mean_mul]

theorem angularMean_abs_le (f : ℝ × ℝ → ℝ) (B : ℝ) (h : ∀ x, |f x| ≤ B) :
    |angularMean f| ≤ B :=
  mean_abs_le _ B fun x => mean_abs_le _ B fun y => h (x, y)

theorem angularMean_sub {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun x => f x - g x) = angularMean f - angularMean g := by
  have h : (fun x => f x - g x) = fun x => f x + (-1) * g x := by
    funext x; ring
  rw [h, angularMean_add (g := fun x => -1 * g x) hf (continuous_const.mul hg),
    angularMean_mul]
  ring

theorem angularMean_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    angularMean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, angularMean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [angularMean, mean]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [angularMean_add (hf i) (continuous_finsetSum _ fun i _ => hf i), ih]

private theorem angularMean_prod (f g : ℝ → ℝ) :
    angularMean (fun p => f p.1 * g p.2) = mean f * mean g := by
  unfold angularMean
  simp_rw [mean_mul, mul_comm (f _), mean_mul]
  ring

private theorem mean_cos (a : ℤ) :
    mean (fun x => cos ((a : ℝ) * x)) = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [mean, intervalIntegral.integral_const, ← two_mul, pi_pos.ne']
  · rw [ite_eq_right ha, mean]
    have hn : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hd (x : ℝ) : HasDerivAt (fun y => sin ((a : ℝ) * y) / a)
        (cos ((a : ℝ) * x)) x := by
      simpa [hn] using (((hasDerivAt_id x).const_mul (a : ℝ)).sin.div_const (a : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [mul_neg, sin_int_mul_pi]

/-- Fourier multiplier of the discrete nearest-neighbour average. -/
@[expose] def walkSymbol (p : ℝ × ℝ) : ℝ := (cos p.1 + cos p.2) / 2

theorem walkSymbol_abs (p : ℝ × ℝ) : |walkSymbol p| ≤ 1 := by
  unfold walkSymbol
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ)), div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by linarith [abs_cos_le_one p.1, abs_cos_le_one p.2])

/-- Fourier coefficient of the j-th power of the averaging symbol. -/
@[expose] def moment (j : ℕ) (a b : ℤ) : ℝ :=
  angularMean fun p => walkSymbol p ^ j * (cos ((a : ℝ) * p.1) * cos ((b : ℝ) * p.2))

theorem moment_zero (a b : ℤ) : moment 0 a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  unfold moment
  simp only [pow_zero, one_mul]
  rw [angularMean_prod (fun x => cos ((a : ℝ) * x)) (fun x => cos ((b : ℝ) * x)),
    mean_cos, mean_cos]
  split_ifs <;> simp_all

theorem moment_succ (j : ℕ) (a b : ℤ) :
    moment (j + 1) a b =
      (moment j (a + 1) b + moment j (a - 1) b +
        (moment j a (b + 1) + moment j a (b - 1))) / 4 := by
  let f (a b : ℤ) (p : ℝ × ℝ) :=
    walkSymbol p ^ j * (cos ((a : ℝ) * p.1) * cos ((b : ℝ) * p.2))
  have hc (a b : ℤ) : Continuous (f a b) := by unfold f walkSymbol; fun_prop
  have he : (fun p : ℝ × ℝ => walkSymbol p ^ (j + 1) *
        (cos ((a : ℝ) * p.1) * cos ((b : ℝ) * p.2))) =
      fun p => (1 / 4 : ℝ) * ((f (a + 1) b p + f (a - 1) b p) +
        (f a (b + 1) p + f a (b - 1) p)) := by
    funext p
    dsimp [f]
    push_cast
    rw [add_mul, sub_mul, add_mul, sub_mul]
    simp only [one_mul, cos_add, cos_sub, pow_succ]
    unfold walkSymbol
    ring
  unfold moment
  rw [he, angularMean_mul]
  rw [angularMean_add (f := fun p => f (a + 1) b p + f (a - 1) b p)
    (g := fun p => f a (b + 1) p + f a (b - 1) p)
    ((hc _ _).add (hc _ _)) ((hc _ _).add (hc _ _)),
    angularMean_add (hc (a + 1) b) (hc (a - 1) b),
    angularMean_add (hc a (b + 1)) (hc a (b - 1))]
  dsimp [f]
  ring

theorem moment_abs (j : ℕ) (a b : ℤ) : |moment j a b| ≤ 1 := by
  unfold moment
  apply angularMean_abs_le
  intro p
  simp only [abs_mul, abs_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (walkSymbol_abs p) j
  rw [one_pow] at h
  have h' := mul_le_mul (abs_cos_le_one ((a : ℝ) * p.1))
    (abs_cos_le_one ((b : ℝ) * p.2)) (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))
  simpa using mul_le_mul h h' (by positivity) (by norm_num : 0 ≤ (1 : ℝ))

theorem angularMean_heat (t : ℝ) (a b : ℤ) :
    angularMean (fun p => exp (-4 * t) * exp (4 * t * walkSymbol p) *
      (cos ((a : ℝ) * p.1) * cos ((b : ℝ) * p.2))) =
      relaxBondLineHeat t a * relaxBondLineHeat t b := by
  have he : (fun p : ℝ × ℝ => exp (-4 * t) * exp (4 * t * walkSymbol p) *
      (cos ((a : ℝ) * p.1) * cos ((b : ℝ) * p.2))) =
      fun p => (exp (-2 * t * (1 - cos p.1)) * cos ((a : ℝ) * p.1)) *
        (exp (-2 * t * (1 - cos p.2)) * cos ((b : ℝ) * p.2)) := by
    funext p
    rw [← exp_add]
    have h : -4 * t + 4 * t * walkSymbol p =
        -2 * t * (1 - cos p.1) + -2 * t * (1 - cos p.2) := by unfold walkSymbol; ring
    rw [h, exp_add]
    ring
  rw [he, angularMean_prod (fun x => exp (-2 * t * (1 - cos x)) * cos ((a : ℝ) * x))
    (fun x => exp (-2 * t * (1 - cos x)) * cos ((b : ℝ) * x))]
  rfl

end

end SigmaModel.RelaxBondLatticeLimit
