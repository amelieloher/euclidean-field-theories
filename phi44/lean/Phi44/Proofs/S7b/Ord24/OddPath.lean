module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S7b.Ord24.Reflection
import Phi44.Proofs.S7b.Ord24.CumulantExpansion
import Phi44.Proofs.S7b.Ord5.ConditionalPath
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.Geometry
import Mathlib.Tactic.Ring

/-!
# The odd-path integrand at even order

At an even number of observations the integrand in e.exact is odd in
the parameter. Its value is the negative integral of the two-factor
cumulant in paper line 1429.
-/

open Filter MeasureTheory Finset Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- At coarse field zero an odd increment and an even number of
observations have an odd cumulant along the reflection path. -/
public theorem oddFactorReflection {H : TorusField (b * N) → ℝ}
    (hH : Continuous H) (hEven : ∀ z, H (-z) = H z)
    (φ : TorusField (b * N)) (s u : ℝ) {k : ℕ} (hk : Even k) (ys : Fin k → TorusSite N)
    (hm : HasJointMoments (conditionalLaw b (shiftedEnergy H φ (-s) u) 0)
      (Fin.cons (oddIncrement H φ) (fun i z => (blockAvg b N *ᵥ z) (ys i)))) :
    let F := Fin.cons (oddIncrement H φ) (fun i z => (blockAvg b N *ᵥ z) (ys i))
    jointCumulant (conditionalLaw b (shiftedEnergy H φ (-s) u) 0) F =
      -jointCumulant (conditionalLaw b (shiftedEnergy H φ s u) 0) F := by
  let F : Fin (k + 1) → TorusField (b * N) → ℝ :=
    Fin.cons (oddIncrement H φ) (fun i z => (blockAvg b N *ᵥ z) (ys i))
  have href : (conditionalLaw b (shiftedEnergy H φ s u) 0).map (fun z => -z) =
      conditionalLaw b (shiftedEnergy H φ (-s) u) 0 := by
    simpa only [neg_zero] using conditionalLaw_reflect hH hEven φ s u (0 : TorusField N)
  have he (i : Fin (k + 1)) (z : TorusField (b * N)) : F i (-z) = (-1 : ℝ) * F i z := by
    induction i using Fin.cases with
    | zero =>
      simp only [F, Fin.cons_zero, oddIncrement, sub_neg_eq_add, ← sub_eq_add_neg, map_neg]
      ring
    | succ i =>
      simp only [F, Fin.cons_succ, Matrix.mulVec_neg, Pi.neg_apply, neg_one_mul]
  have h := cumulant_map_sign _ (fun z => -z) continuous_neg.measurable F (href.symm ▸ hm)
    (fun _ => -1) he
  rw [href, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ, hk.neg_one_pow,
    one_mul, neg_one_mul] at h
  exact h

/-- At even order the odd-path integrand in e.exact starts at zero
and is the integral of the next parameter derivative. -/
public theorem evenOrderOddPath (hparam : JointCumulant.DerivParameter.Stmt)
    {H : TorusField (b * N) → ℝ} (hH : Continuous H) (hEven : ∀ z, H (-z) = H z)
    (φ : TorusField (b * N)) {k : ℕ} (hk : Even k) (ys : Fin k → TorusSite N)
    {c : ℝ} (hc : 0 < c) (hO : HasBoundedHigherDerivs (oddIncrement H φ))
    (hV₀ : ContDiff ℝ ∞ (shiftedEnergy H φ 0 1))
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (shiftedEnergy H φ s 1) 0))
    (hm : HasJointMoments (conditionalLaw b (shiftedEnergy H φ 0 1) 0)
      (Fin.cons (oddIncrement H φ) (fun i z => (blockAvg b N *ᵥ z) (ys i))))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let V := fun t => shiftedEnergy H φ t 1
    let O := oddIncrement H φ
    let F := Fin.cons O (fun i z => (blockAvg b N *ᵥ z) (ys i))
    jointCumulant (conditionalLaw b (V s) 0) F =
      -(∫ t in (0 : ℝ)..s, jointCumulant (conditionalLaw b (V t) 0) (Fin.cons O F)) := by
  let V := fun t => shiftedEnergy H φ t 1
  let O := oddIncrement H φ
  let F : Fin (k + 1) → TorusField (b * N) → ℝ := Fin.cons O (fun i z => (blockAvg b N *ᵥ z) (ys i))
  have hzero : jointCumulant (conditionalLaw b (V 0) 0) F = 0 := by
    have hh := oddFactorReflection hH hEven φ 0 1 hk ys (by simpa only [neg_zero] using hm)
    dsimp only at hh
    simp only [neg_zero] at hh
    change jointCumulant (conditionalLaw b (V 0) 0) F = -jointCumulant (conditionalLaw b (V 0) 0) F at hh
    linarith only [hh]
  have hV (t : ℝ) : conditionalPotential b (V t) 0 =
      fun z => conditionalPotential b (V 0) 0 z + t * O z := by
    funext z
    simp only [V, conditionalPotential, shiftedEnergy, O, zero_mul, add_zero]
    ring
  have hb (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) s) :
      HessianGE c (fun z => conditionalPotential b (V 0) 0 z + t * O z) := by
    rw [← hV]
    exact hco t (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hs ht)
  have hF : ∀ i, HasExpGrowth (F i) :=
    Fin.cases (ordFive_hasExpGrowth hO) (fun i => ordFive_observation_growth (b := b) (ys i))
  have hh := (cumulantExpansion hparam (ordFive_potential_hessian hV₀ (0 : TorusField N)).1 hO hc
    hb (by omega : 1 ≤ k + 1) F hF).1
  let μ := fun t => gibbsLaw (fun z => conditionalPotential b (V 0) 0 z + t * O z)
  change jointCumulant (μ s) F - jointCumulant (μ 0) F =
    -(∫ t in (0 : ℝ)..s, jointCumulant (μ t) (Fin.cons O F)) at hh
  have hμ (t : ℝ) : μ t = conditionalLaw b (V t) 0 := congrArg gibbsLaw (hV t).symm
  simpa only [hμ, hzero, sub_zero] using hh

end Phi44.Proofs.Ord24
