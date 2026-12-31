module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord24.ConditionalPath

/-!
# Comparing the odd-path cumulant with its Gaussian endpoint

The affine deformation in paper line 1485 adds one scalar factor
to a cumulant with two odd factors. Its accumulated error is bounded
by the product of those three local sizes.
-/

open Filter MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b N k : ℕ} [NeZero b] [NeZero N]

/-- At fixed odd parameter, deform the two-factor cumulant to the
quadratic law and bound the error by Corollary 7.12. -/
public theorem oddDeformation (hparam : JointCumulant.DerivParameter.Stmt)
    {V : ℝ → TorusField (b * N) → ℝ} {D O : TorusField (b * N) → ℝ}
    (hV : ∀ τ, V τ = fun z => V 0 z + τ * D z)
    (hV₀ : ContDiff ℝ ∞ (V 0)) (hD : HasBoundedHigherDerivs D)
    (hO : HasExpGrowth O) {c : ℝ} (hc : 0 < c)
    (p : TorusField N) (ys : Fin k → TorusSite N) (hk : 1 ≤ k)
    (hco : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (V τ) p))
    {r R C d a : ℝ} {w : TorusField (b * N)} {wbar : TorusField N}
    (hW : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ScalarBound r R C w wbar (V τ) p ys)
    (hDL : IsLocalFactor (r / 16) 5 d 1 (fun z (_ : Fin 0 → TorusSite (b * N)) => D z))
    (hOL : IsLocalFactor (r / 16) 5 a (fun x => √(w x)) (fun z (_ : Fin 0 → TorusSite (b * N)) => O z)) :
    |observedCumulant (V 1) p ys ![O, O] - observedCumulant (V 0) p ys ![O, O]| ≤
      C * (d * a * a) * envGrowth R wbar ys p := by
  have hF (i : Fin 2) : HasExpGrowth (![O, O] i) := by
    fin_cases i <;> exact hO
  apply conditionalChange hparam hV hV₀ hD hc p ys hk hco ![O, O] hF
  intro τ hτ
  have hD₀ : IsLocalFactor (r / 16) 5 d (fun x => w x ^ (0 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => D z) := by
    simpa only [Real.rpow_zero, show (fun _ : TorusSite (b * N) => (1 : ℝ)) = (1 : TorusField (b * N)) from rfl]
      using hDL
  have hO₁ : IsLocalFactor (r / 16) 5 a (fun x => w x ^ (1 / 2 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * N)) => O z) := by
    simpa only [Real.sqrt_eq_rpow] using hOL
  rw [show Fin.cons D ![O, O] = ![D, O, O] from by funext i; fin_cases i <;> rfl]
  simpa only [show (0 : ℝ) + 1 / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one] using
    bound_triple (hW τ hτ) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      (by norm_num : (0 : ℝ) + 1 / 2 + 1 / 2 ≤ 1) hD₀ hO₁ hO₁

end Phi44.Proofs.Ord24
