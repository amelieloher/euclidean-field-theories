module

public import KPZ.Statements.Sec05.Interval
import KPZ.Proofs.Sec05.Trial.Recursion
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec05.Trial.Insertion
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Backward mild trials and polynomial weights

The backward evolution in Step 2 of the proof of Proposition 5.15.
-/

open MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.Interval

/-- Coefficients of the truncated exponential, before truncation. -/
@[expose] public noncomputable def coefficient (c : ℕ) (y : ℝ) : ℝ :=
  y ^ c / (Nat.factorial c : ℝ)

public theorem coefficient_smooth (c : ℕ) : ContDiff ℝ 3 (coefficient c) :=
  (contDiff_id.pow c).div_const _

public theorem coefficient_deriv (b c : ℕ) (y : ℝ) :
    iteratedDeriv b (coefficient c) y = if b ≤ c then coefficient (c - b) y else 0 := by
  unfold coefficient
  rw [iteratedDeriv_div_const, iteratedDeriv_pow]
  by_cases h : b ≤ c
  · rw [ite_eq_left h]
    have he : ((c - b).factorial : ℝ) * (c.descFactorial b : ℝ) = (c.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial h
    rw [← he]
    have hf : ((c - b).factorial : ℝ) ≠ 0 := by positivity
    have hd : (c.descFactorial b : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr h))
    field_simp
  · simp only [ite_eq_right h, Nat.descFactorial_of_lt (Nat.lt_of_not_ge h),
      Nat.cast_zero, zero_mul, zero_div]

public theorem coefficient_zero (c : ℕ) : coefficient c 0 = if c = 0 then 1 else 0 := by
  cases c <;> simp [coefficient]

public theorem coefficient_growth (c : ℕ) :
    ∃ C N : ℝ, ∀ b ≤ 3, ∀ y, |iteratedDeriv b (coefficient c) y| ≤ C * Real.exp (N * |y|) := by
  refine ⟨1, 1, fun b _ y => ?_⟩
  rw [one_mul, one_mul, coefficient_deriv]
  by_cases h : b ≤ c
  · rw [ite_eq_left h, coefficient, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg ((c - b).factorial) : (0 : ℝ) ≤ _)]
    exact Real.pow_div_factorial_le_exp _ (abs_nonneg y) _
  · rw [ite_eq_right h, abs_zero]
    exact (Real.exp_pos _).le

variable (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (s : ℝ) (D : ℕ → ℝ)
variable {n : ℕ} (f : (Fin n → Plane) → ℝ)

/-- The source in the backward mild equation for the trial indexed by j. -/
@[expose] public noncomputable def trialSource :
    (j : ℕ) → ℝ → ℕ → (Fin (n + 2 * j) → Plane) → ℝ
  | 0 => fun _ _ _ => 0
  | j + 1 => fun τ c =>
    insertion (periodize l (referenceMultiplier η d v (D j)))
      (trialTest η d v l s D f j τ) c

public theorem trialTest_zero (j c : ℕ) :
    trialTest η d v l s D f j 0 c =
      match j with
      | 0 => if c = 0 then f else 0
      | _ + 1 => 0 := by
  cases j with
  | zero =>
    simp only [trialTest, add_zero]
    split
    · funext X
      rw [freeTransfer, ite_eq_right (lt_irrefl s)]
    · rfl
  | succ j =>
    funext X
    exact intervalIntegral.integral_same

public theorem trial_mild (j c : ℕ) (T t : ℝ) (Z : Fin (n + 2*j) → Plane) :
    trialTest η d v l s D f j (T-t) c Z =
      freeTransfer l (s+T-T) (s+T-t) (trialTest η d v l s D f j 0 c) Z +
        ∫ r in t..T, freeTransfer l (s+T-r) (s+T-t)
          (trialSource η d v l s D f j (T-r) c) Z := by
  have hfree (m : ℕ) (a b : ℝ) (X : Fin m → Plane) :
      freeTransfer l a b (0 : (Fin m → Plane) → ℝ) X = 0 := by
    unfold freeTransfer
    split <;> simp
  rw [trialTest_zero, add_sub_cancel_right]
  cases j with
  | zero =>
    rw [show s + T - t = s + (T-t) by ring]
    simp only [trialSource, trialTest]
    have he (r : ℝ) : freeTransfer l (s+T-r) (s+(T-t)) (fun _ => 0) Z = 0 :=
      hfree n _ _ Z
    simp only [he, intervalIntegral.integral_zero, add_zero]
    split
    · rfl
    · exact (hfree n _ _ Z).symm
  | succ j =>
    rw [show s + T - t = s + (T-t) by ring]
    simp only [hfree, zero_add, trialTest]
    let F (r : ℝ) := freeTransfer l (s+r) (s+(T-t))
      (trialSource η d v l s D f (j+1) r c) Z
    have h := intervalIntegral.integral_comp_sub_left (a := t) (b := T) F T
    simp only [sub_self] at h
    change (∫ r in (0 : ℝ)..T-t, F r) = _
    rw [← h]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [F, show s + T - r = s + (T-r) by ring]

public theorem trialSource_measurable (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤)
    (hD : ∀ j, 0 < D j) (hf : Measurable f) (j c : ℕ) :
    Measurable (Function.uncurry (fun τ => trialSource η d v l s D f j τ c)) := by
  cases j with
  | zero => exact measurable_const
  | succ j =>
    exact Trial.measurable_insertion_param
      (Trial.continuous_multiplier η hd (hD j) hl hlt).measurable
      (fun b => Trial.trial_measurable η hd hl hlt s D hD hf j b) c

public theorem trialSource_periodic (hf : IsPeriodicTest l f) (j c : ℕ) (τ : ℝ) :
    IsPeriodicTest l (trialSource η d v l s D f j τ c) := by
  cases j with
  | zero => intro β _ X; rfl
  | succ j =>
    exact Trial.insertion_periodic
      (fun b => Trial.trial_periodic η d v l s D hf j b τ) _ c

end KPZ.Interval
