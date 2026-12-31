module

public import Phi44.Defs.S7b.ModeShift
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Proofs.S7b.Ord5.LocalJets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S7b.Ord24.ConditionalPath
import Phi44.Proofs.S7b.Ord24.OddRemainder
import Phi44.Proofs.S7b.Ord24.ZeroFieldEnvelope
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.LocalPieces
import Mathlib.Tactic.Ring

/-!
# The quadratic odd-path error

The two odd factors carry a full weight after multiplying their
half-weights (paper line 1479).
-/

open Filter MeasureTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- At fixed parameters, the odd part of the second-order difference
is bounded by the quadratic size times the renewed weight. -/
public theorem oddTwoError (hparam : JointCumulant.DerivParameter.Stmt)
    {K : AdmConstants} {ε : ℝ} {H : TorusField (b * n) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hε : ε ∈ Ioc 0 1) (hr : 0 < K.ϱ') (hρ : 0 < K.ϱ)
    (φ w : TorusField (b * n)) (hAdm : AdmAtField K ε H φ w)
    (ys : Fin 2 → TorusSite n)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {wbar : TorusField n} (hwbar : IsWeight wbar)
    (hV₀ : ContDiff ℝ ∞ (shiftedEnergy H φ 0 1))
    (hO : HasBoundedHigherDerivs (oddIncrement H φ))
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (shiftedEnergy H φ s 1) 0))
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, ScalarBound K.ϱ' K.ϱ C w wbar (shiftedEnergy H φ s 1) 0 ys) :
    let O := oddIncrement H φ
    |∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
      jointCumulant (conditionalLaw b (shiftedEnergy H φ t 1) 0)
        (Fin.cons O (Fin.cons O (fun i z => (blockAvg b n *ᵥ z) (ys i))))| ≤
      C * (ordFiveLocalCost K.ϱ') ^ 2 * convexExpMass K.ϱ / 2 * ε ^ 2 * env K.ϱ wbar ys := by
  let V := fun t => shiftedEnergy H φ t 1
  let O := oddIncrement H φ
  let L := ordFiveLocalCost K.ϱ'
  let g := fun t => observedCumulant (V t) 0 ys ![O, O]
  have hV (s : ℝ) : V s = fun z => V 0 z + s * O z := by
    funext z
    simp only [V, O, shiftedEnergy, zero_mul, add_zero]
  have hOG := ordFive_hasExpGrowth hO
  have hObs (i : Fin 2) : HasExpGrowth (![O, O] i) := by
    fin_cases i <;> exact hOG
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := by
    intro s hs
    exact (conditionalParameter hparam hV hV₀ hO hc 0 ys (by decide : 1 ≤ 2)
      (hco s hs) ![O, O] hObs).continuousAt.continuousWithinAt
  have hLocal : IsLocalFactor (K.ϱ' / 16) 5 (ε * L) (fun x => w x ^ (1 / 2 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => O z) := by
    simpa only [Real.sqrt_eq_rpow] using (ordFive_local_odd hH hAdm hε hr).1
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |g s - 0| ≤ C * (ε * L * (ε * L)) * (convexExpMass K.ϱ * env K.ϱ wbar ys) := by
    rw [sub_zero]
    have hb := bound_pair (hW s hs) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≤ 1) hLocal hLocal
    simp only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (zeroFieldEnvelope hρ le_rfl (fun x => (hwbar x).1) ys)
      (mul_nonneg hC (mul_nonneg hLocal.nonneg hLocal.nonneg)))
  have he := oddRemainder hg hbound
  simp only [zero_div, sub_zero] at he
  have happ (Ω : Fin 2 → TorusField (b * n) → ℝ) :
      Fin.append ![O, O] Ω = Fin.cons O (Fin.cons O Ω) := by funext i; fin_cases i <;> rfl
  simp only [g, observedCumulant, happ] at he
  exact he.trans_eq (by unfold L; ring)

end Phi44.Proofs.Ord24
