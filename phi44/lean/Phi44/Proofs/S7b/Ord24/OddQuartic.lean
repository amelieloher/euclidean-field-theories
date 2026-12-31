module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Proofs.S7b.Ord5.Remainders
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord24.ConditionalPath
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord24.CubicPairError
import Phi44.Proofs.S7b.Ord24.OddDeformation
import Phi44.Proofs.S7b.Ord24.OddRemainder

/-!
# The quartic odd-path remainder

The signed Gaussian cubic pair is retained and both errors in paper
line 1485 are bounded by the local sizes.
-/

open Filter MeasureTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- At fixed parameters, the double integral differs from half the
Gaussian cubic pair by the weighted deformation and Taylor errors. -/
public theorem oddQuarticError (hparam : JointCumulant.DerivParameter.Stmt)
    (hlin : JointCumulant.multilinear.Stmt)
    (V : ℝ → ℝ → TorusField (b * n) → ℝ) (O : TorusField (b * n) → ℝ)
    (D : ℝ → TorusField (b * n) → ℝ)
    (hVτ : ∀ τ s, V τ s = fun z => V 0 s z + τ * D s z)
    (hVs : ∀ s, V 1 s = fun z => V 1 0 z + s * O z)
    (hV₀ : ∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ (V 0 s))
    (hV₁ : ContDiff ℝ ∞ (V 1 0))
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, HasBoundedHigherDerivs (D s))
    (hO : HasBoundedHigherDerivs O) (hVconst : ∀ s, V 0 s = V 0 0)
    {c : ℝ} (hc : 0 < c) (p : TorusField n) (ys : Fin 4 → TorusSite n)
    (hco : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      HessianGE c (conditionalPotential b (V τ s) p))
    (hprob : IsProbabilityMeasure (conditionalLaw b (V 0 0) p))
    (hm : ∀ a : ℝ, Integrable (fun z : TorusField (b * n) => Real.exp (a * ‖z‖))
      (conditionalLaw b (V 0 0) p))
    {r R C d a q : ℝ} {w : TorusField (b * n)} {wbar : TorusField n}
    (hW : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ScalarBound r R C w wbar (V τ s) p ys)
    (hDL : ∀ s ∈ Icc (0 : ℝ) 1, IsLocalFactor (r / 16) 5 q 1
      (fun z (_ : Fin 0 → TorusSite (b * n)) => D s z))
    (hOL : IsLocalFactor (r / 16) 5 a (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => O z))
    (hCL : IsLocalFactor (r / 16) 5 a (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveTaylorTerm O 3 z))
    (hRL : IsLocalFactor (r / 16) 5 d (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveRemainder O {3} z)) :
    let T := ordFiveTaylorTerm O 3
    |(∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, observedCumulant (V 1 t) p ys ![O, O]) -
      observedCumulant (V 0 0) p ys ![T, T] / 2| ≤
      ((C * (q * a * a) + 2 * C * (d * a)) * envGrowth R wbar ys p) / 2 := by
  let T := ordFiveTaylorTerm O 3
  have I₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hOG := ordFive_hasExpGrowth hO
  have hObs (i : Fin 2) : HasExpGrowth (![O, O] i) := by
    fin_cases i <;> exact hOG
  apply oddRemainder
  · intro s hs
    exact (conditionalParameter hparam hVs hV₁ hO hc p ys (by decide : 1 ≤ 4)
      (hco 1 I₁ s hs) ![O, O] hObs).continuousAt.continuousWithinAt
  · intro s hs
    have h₁ := oddDeformation hparam (fun τ => hVτ τ s) (hV₀ s hs) (hD s hs) hOG hc p ys
      (by decide : 1 ≤ 4) (fun τ ht => hco τ ht s hs) (fun τ ht => hW τ ht s hs) (hDL s hs) hOL
    rw [hVconst s] at h₁
    have h₂ := cubicPairError hlin hprob hm (hW 0 I₀ 0 I₀) O hOG hOL hCL hRL
    let x := observedCumulant (V 1 s) p ys ![O, O]
    let y := observedCumulant (V 0 0) p ys ![O, O]
    let z := observedCumulant (V 0 0) p ys ![T, T]
    change |x - z| ≤ _
    rw [show x - z = (x - y) + (y - z) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end Phi44.Proofs.Ord24
