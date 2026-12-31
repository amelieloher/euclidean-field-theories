module

public import KPZ.Defs.TrialOperators
public import KPZ.Statements.Sec05.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Separating the scalar strengths from the profile integrals in Lemma 6.6. -/

open MeasureTheory
open scoped ENNReal Interval

namespace KPZ.OneStep

private theorem freeTransfer_const_mul (l : ℝ≥0∞) {n : ℕ} (r t a : ℝ)
    (f : (Fin n → Plane) → ℝ) (Z : Fin n → Plane) :
    freeTransfer l r t (fun X => a * f X) Z = a * freeTransfer l r t f Z := by
  unfold freeTransfer
  split_ifs
  · simp_rw [mul_left_comm _ a, integral_const_mul]
  · rfl

private theorem insertion_scale {n : ℕ} (W : Plane → ℝ) (f : ℕ → (Fin n → Plane) → ℝ)
    (a b : ℝ) (c : ℕ) (Z : Fin (n+2) → Plane) :
    insertion (fun x => a * W x) (fun k X => b * f k X) c Z = (b*a) * insertion W f c Z := by
  classical
  unfold insertion insertionJet
  have hshift (k : ℕ) (X : Fin n → Plane) :
      (if k ≤ c then fun X => b * f (c-k) X else 0) X =
        b * (if k ≤ c then f (c-k) else 0) X := by
    split_ifs <;> simp only [Pi.zero_apply, mul_zero]
  simp only [hshift, ← Finset.mul_sum]
  rw [← mul_assoc]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

private theorem referenceMultiplier_eq_profile (η : Mollifier) (d v D : ℝ) :
    referenceMultiplier η d v D = fun x => trialStrength η d v D * trialProfile η d D x := by
  funext x
  by_cases h : 2 * d ≤ D
  · simp only [referenceMultiplier, trialStrength, trialProfile, ite_eq_left h]
  · simp only [referenceMultiplier, trialStrength, trialProfile, ite_eq_right h, pairPotential]

public theorem periodized_multiplier_eq_profile (η : Mollifier) (d v D : ℝ)
    (l : ℝ≥0∞) :
    periodize l (referenceMultiplier η d v D) =
      fun x => trialStrength η d v D * periodize l (trialProfile η d D) x := by
  funext x
  rw [referenceMultiplier_eq_profile]
  change (∑' β : lattice l, trialStrength η d v D * trialProfile η d D (x - β)) = _
  rw [tsum_mul_left]
  rfl

public theorem trialTest_eq_strength_mul_profile (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (s : ℝ) (D : ℕ → ℝ) {n : ℕ} (f : (Fin n → Plane) → ℝ) (q : ℕ) (t : ℝ)
    (c : ℕ) (Z : Fin (n+2*q) → Plane) :
    trialTest η d v l s D f q t c Z =
      (∏ h ∈ Finset.range q, trialStrength η d v (D h)) *
        profileTrialTest η d l s D f q t c Z := by
  classical
  induction q generalizing t c with
  | zero => simp only [trialTest, profileTrialTest, Finset.range_zero, Finset.prod_empty, one_mul]
  | succ q ih =>
    rw [trialTest, profileTrialTest, Finset.prod_range_succ, ← intervalIntegral.integral_const_mul]
    dsimp only
    apply congrArg (fun g : ℝ → ℝ => ∫ r in (0 : ℝ)..t, g r)
    funext r
    rw [← freeTransfer_const_mul]
    congr 1
    funext X
    have htests : trialTest η d v l s D f q r = fun k Y =>
        (∏ h ∈ Finset.range q, trialStrength η d v (D h)) *
          profileTrialTest η d l s D f q r k Y := by
      funext k Y
      exact ih r k Y
    rw [htests]
    rw [periodized_multiplier_eq_profile]
    exact insertion_scale (periodize l (trialProfile η d (D q)))
      (profileTrialTest η d l s D f q r) (trialStrength η d v (D q))
      (∏ h ∈ Finset.range q, trialStrength η d v (D h)) c X

end KPZ.OneStep
