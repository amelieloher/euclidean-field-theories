module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord24.Exact
import Phi44.Proofs.S7b.Ord24.Reflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The preliminary cubic bound in Proposition 7.13

At the even endpoints the three-observation cumulants vanish by
reflection. Line 1454 then bounds the one-factor integral in e.exact.
-/

open MeasureTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Reflection relates observation cumulants along the shifted path at
opposite parameters and opposite coarse fields. -/
public theorem observationReflection {H : TorusField (b * N) → ℝ}
    (hH : Continuous H) (hEven : ∀ z, H (-z) = H z)
    (φ : TorusField (b * N)) (s u : ℝ) (p : TorusField N)
    {k : ℕ} (ys : Fin k → TorusSite N)
    (hm : HasJointMoments (conditionalLaw b (shiftedEnergy H φ (-s) u) (-p))
      (fun i z => (blockAvg b N *ᵥ z) (ys i))) :
    jointCumulant (conditionalLaw b (shiftedEnergy H φ (-s) u) (-p)) (fun i z => (blockAvg b N *ᵥ z) (ys i)) =
      (-1 : ℝ) ^ k *
        jointCumulant (conditionalLaw b (shiftedEnergy H φ s u) p) (fun i z => (blockAvg b N *ᵥ z) (ys i)) := by
  rw [← conditionalLaw_reflect hH hEven φ s u p] at hm ⊢
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    cumulant_map_sign _ (fun z => -z) continuous_neg.measurable _ hm (fun _ => -1)
      (fun i z => by simp only [Matrix.mulVec_neg, Pi.neg_apply, neg_one_mul])

/-- The order-three entry is bounded by the supremum of the odd-path
integrand over a unit interval. The integrand is continuous by e.exact. -/
public theorem preliminaryCubic (hmode : ModeShift.Stmt) (himage : StepImage.Derivatives.Stmt)
    (hparam : JointCumulant.DerivParameter.Stmt)
    {K : AdmConstants} {m : ℕ} {ε : ℝ} {H : TorusField (b * N) → ℝ}
    (hH : IsStepAdmissible K b m (b * N) ε H) (p : TorusField N)
    (φ : TorusField (b * N)) (hφ : IsMode b H p φ)
    {c : ℝ} (hc : 0 < c)
    (hbase : HasBoundedHigherDerivs H) (hco : ∀ z', HessianGE c (conditionalPotential b H z'))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, HasBoundedHigherDerivs (shiftedEnergy H φ s 1) ∧
      ∀ z', HessianGE c (conditionalPotential b (shiftedEnergy H φ s 1) z'))
    (ys : Fin 3 → TorusSite N) {C : ℝ}
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      |jointCumulant (conditionalLaw b (shiftedEnergy H φ s 1) 0)
        (Fin.cons (oddIncrement H φ) (fun i z => (blockAvg b N *ᵥ z) (ys i)))| ≤ C) :
    |derivEntry 3 (rgStep b N H) p ys| ≤ C := by
  let Ω := fun i z => (blockAvg b N *ᵥ z) (ys i)
  have hEven := hH.1.2.1.2.1
  have zeroCum (u : ℝ)
      (hm : HasJointMoments (conditionalLaw b (shiftedEnergy H φ 0 u) 0) Ω) :
      jointCumulant (conditionalLaw b (shiftedEnergy H φ 0 u) 0) Ω = 0 := by
    have hh := observationReflection hbase.contDiff.continuous hEven φ 0 u 0 ys (by simpa only [neg_zero] using hm)
    simp only [neg_zero] at hh
    change jointCumulant (conditionalLaw b (shiftedEnergy H φ 0 u) 0) Ω =
      (-1 : ℝ) ^ 3 * jointCumulant (conditionalLaw b (shiftedEnergy H φ 0 u) 0) Ω at hh
    linarith only [hh]
  have h₀ := (himage b N H c hc hbase hco).2.2.2 3 (by decide) 0 ys
  have he := hs 0 ⟨le_rfl, zero_le_one⟩
  have h₁ := (himage b N (shiftedEnergy H φ 0 1) c hc he.1 he.2).2.2.2 3 (by decide) 0 ys
  have hb : shiftedEnergy H φ 0 0 = H := by funext z; simp only [shiftedEnergy, zero_mul, add_zero]
  have hz₀ : derivEntry 3 (rgStep b N H) 0 ys = 0 := by
    have hz := zeroCum 0 (hb.symm ▸ h₀.1)
    rw [hb] at hz
    have heq := h₀.2
    simp only [show ¬ (3 : ℕ) = 2 by decide, false_and, ite_false, zero_sub] at heq
    change derivEntry 3 (rgStep b N H) 0 ys = -jointCumulant (conditionalLaw b H 0) Ω at heq
    rw [heq, hz, neg_zero]
  have hz₁ : derivEntry 3 (rgStep b N (shiftedEnergy H φ 0 1)) 0 ys = 0 := by
    have hz := zeroCum 1 h₁.1
    have heq := h₁.2
    simp only [show ¬ (3 : ℕ) = 2 by decide, false_and, ite_false, zero_sub] at heq
    change derivEntry 3 (rgStep b N (shiftedEnergy H φ 0 1)) 0 ys =
      -jointCumulant (conditionalLaw b (shiftedEnergy H φ 0 1) 0) Ω at heq
    rw [heq, hz, neg_zero]
  have hex := exactImageDifference hmode himage hparam hH p φ hφ hc hbase hco hs (by decide : 2 ≤ 3) ys
  dsimp only at hex
  rw [hz₀, hz₁, sub_zero, sub_zero, zero_add] at hex
  rw [hex, ← Real.norm_eq_abs]
  have hh (s : ℝ) (ht : s ∈ uIoc (0 : ℝ) 1) :
      ‖jointCumulant (conditionalLaw b (shiftedEnergy H φ s 1) 0)
        (Fin.cons (oddIncrement H φ) Ω)‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact hbound s (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht)
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hh

end Phi44.Proofs.Ord24
