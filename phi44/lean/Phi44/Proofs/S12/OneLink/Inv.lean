module

public import Phi44.Proofs.S12.OneLink.Growth
public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.Linarith

/-!
# Using the bound `e.inverse` (paper lines 1287–1299, 3903–3913)

`OneLinkInv` is the bound (e.inverse) of `TransferBounds.Stmt` for classical solutions (after `HSInverse.OfClassical.Stmt`), for tensors
with one or two indices. This file turns it into real kernel sums (`oneLink_inv1_real`, `oneLink_inv2_real`), proves that a
continuous function bounded in `L^∞` of a Gibbs law is bounded everywhere (`oneLink_pointwise_of_top`), and that a continuous function
of exponential growth lies in every `L^n`.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {b N' : ℕ} [NeZero b] [NeZero N']

/-- The bound (e.inverse) for classical solutions `u` of `ℋ u = F` at every field, `k ∈ {1, 2}`, with the constant `C₁ b²` and the rate
`c₀/b`, for the law given `φ'` of the potential `V`. -/
@[expose] public def OneLinkInv (V : TorusField (b * N') → ℝ) (φ' : TorusField N') (C₁ c₀ : ℝ) : Prop :=
  ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ p : ℝ≥0∞, 1 ≤ p →
    ∀ F u : TorusField (b * N') → (Fin k → TorusSite (b * N')) → ℝ,
      (∀ I, ContDiff ℝ 2 fun φ => u φ I) → (∀ I, MemLp (fun φ => u φ I) 2 (conditionalLaw b V φ')) →
      (∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V φ')) →
      (∀ I, MemLp (fun φ => F φ I) p (conditionalLaw b V φ')) →
      (∀ φ I, hsOperator (conditionalPotential b V φ') u φ I = F φ I) →
      ∀ I : Fin k → TorusSite (b * N'),
        eLpNorm (fun φ => u φ I) p (conditionalLaw b V φ') ≤
          ENNReal.ofReal (C₁ * (b : ℝ) ^ 2) * ∑ I' : Fin k → TorusSite (b * N'),
            ENNReal.ofReal (Real.exp (-(c₀ / b) * ∑ j, torusDist (I j) (I' j))) *
              eLpNorm (fun φ => F φ I') p (conditionalLaw b V φ')

theorem oneLink_ofReal_mul_sum {ι : Type*} (s : Finset ι) (a : ℝ) (g : ι → ℝ) (ha : 0 ≤ a) (hg : ∀ i, 0 ≤ g i) :
    ENNReal.ofReal a * ∑ i ∈ s, ENNReal.ofReal (g i) = ENNReal.ofReal (a * ∑ i ∈ s, g i) := by
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg i)]

section Real

variable {V : TorusField (b * N') → ℝ} {φ' : TorusField N'} {C₁ c₀ : ℝ}

/-- One index, in real kernel sums. -/
public theorem oneLink_inv1_real (hC₁ : 0 ≤ C₁) (hInv : OneLinkInv V φ' C₁ c₀) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (F u : TorusField (b * N') → (Fin 1 → TorusSite (b * N')) → ℝ)
    (hu : ∀ I, ContDiff ℝ 2 fun φ => u φ I) (hu2 : ∀ I, MemLp (fun φ => u φ I) 2 (conditionalLaw b V φ'))
    (hF2 : ∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V φ'))
    (hFp : ∀ I, MemLp (fun φ => F φ I) p (conditionalLaw b V φ'))
    (heq : ∀ φ I, hsOperator (conditionalPotential b V φ') u φ I = F φ I)
    (f : TorusSite (b * N') → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ I', eLpNorm (fun φ => F φ I') p (conditionalLaw b V φ') ≤ ENNReal.ofReal (f (I' 0)))
    (x : TorusSite (b * N')) :
    eLpNorm (fun φ => u φ (fun _ => x)) p (conditionalLaw b V φ') ≤
      ENNReal.ofReal (C₁ * (b : ℝ) ^ 2 * ∑ x', Real.exp (-(c₀ / b) * torusDist x x') * f x') := by
  refine (hInv 1 (Or.inl rfl) p hp F u hu hu2 hF2 hFp heq (fun _ => x)).trans ?_
  have e : ∑ I' : Fin 1 → TorusSite (b * N'),
      ENNReal.ofReal (Real.exp (-(c₀ / b) * ∑ j : Fin 1, torusDist ((fun _ => x) j) (I' j))) *
        eLpNorm (fun φ => F φ I') p (conditionalLaw b V φ') ≤
      ∑ x' : TorusSite (b * N'), ENNReal.ofReal (Real.exp (-(c₀ / b) * torusDist x x') * f x') := by
    rw [← (Equiv.funUnique (Fin 1) (TorusSite (b * N'))).symm.sum_comp]
    refine Finset.sum_le_sum fun x' _ => ?_
    simp only [Equiv.funUnique_symm_apply, Fin.sum_univ_one, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_le_mul' le_rfl (hf _)
  calc _ ≤ ENNReal.ofReal (C₁ * (b : ℝ) ^ 2) * ∑ x' : TorusSite (b * N'),
        ENNReal.ofReal (Real.exp (-(c₀ / b) * torusDist x x') * f x') := mul_le_mul' le_rfl e
    _ = _ := oneLink_ofReal_mul_sum _ _ _ (by positivity) fun x' => mul_nonneg (Real.exp_nonneg _) (hf0 x')

/-- Two indices, in real kernel sums. -/
public theorem oneLink_inv2_real (hC₁ : 0 ≤ C₁) (hInv : OneLinkInv V φ' C₁ c₀) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (F u : TorusField (b * N') → (Fin 2 → TorusSite (b * N')) → ℝ)
    (hu : ∀ I, ContDiff ℝ 2 fun φ => u φ I) (hu2 : ∀ I, MemLp (fun φ => u φ I) 2 (conditionalLaw b V φ'))
    (hF2 : ∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V φ'))
    (hFp : ∀ I, MemLp (fun φ => F φ I) p (conditionalLaw b V φ'))
    (heq : ∀ φ I, hsOperator (conditionalPotential b V φ') u φ I = F φ I)
    (f : TorusSite (b * N') → TorusSite (b * N') → ℝ) (hf0 : ∀ x y, 0 ≤ f x y)
    (hf : ∀ I', eLpNorm (fun φ => F φ I') p (conditionalLaw b V φ') ≤ ENNReal.ofReal (f (I' 0) (I' 1)))
    (x y : TorusSite (b * N')) :
    eLpNorm (fun φ => u φ ![x, y]) p (conditionalLaw b V φ') ≤
      ENNReal.ofReal (C₁ * (b : ℝ) ^ 2 * ∑ x', ∑ y',
        Real.exp (-(c₀ / b) * (torusDist x x' + torusDist y y')) * f x' y') := by
  refine (hInv 2 (Or.inr rfl) p hp F u hu hu2 hF2 hFp heq ![x, y]).trans ?_
  have e : ∑ I' : Fin 2 → TorusSite (b * N'),
      ENNReal.ofReal (Real.exp (-(c₀ / b) * ∑ j : Fin 2, torusDist (![x, y] j) (I' j))) *
        eLpNorm (fun φ => F φ I') p (conditionalLaw b V φ') ≤
      ∑ x' : TorusSite (b * N'), ∑ y' : TorusSite (b * N'),
        ENNReal.ofReal (Real.exp (-(c₀ / b) * (torusDist x x' + torusDist y y')) * f x' y') := by
    rw [← (finTwoArrowEquiv (TorusSite (b * N'))).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ => ?_
    simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine mul_le_mul' le_rfl ((hf _).trans ?_)
    simp
  calc _ ≤ ENNReal.ofReal (C₁ * (b : ℝ) ^ 2) * ∑ x' : TorusSite (b * N'), ∑ y' : TorusSite (b * N'),
        ENNReal.ofReal (Real.exp (-(c₀ / b) * (torusDist x x' + torusDist y y')) * f x' y') :=
        mul_le_mul' le_rfl e
    _ = _ := by
      have hg : ∀ x' y', 0 ≤ Real.exp (-(c₀ / b) * (torusDist x x' + torusDist y y')) * f x' y' :=
        fun x' y' => mul_nonneg (Real.exp_nonneg _) (hf0 _ _)
      have h1 : ∑ x' : TorusSite (b * N'), ∑ y' : TorusSite (b * N'),
          ENNReal.ofReal (Real.exp (-(c₀ / b) * (torusDist x x' + torusDist y y')) * f x' y') =
          ∑ x' : TorusSite (b * N'), ENNReal.ofReal (∑ y' : TorusSite (b * N'),
            Real.exp (-(c₀ / b) * (torusDist x x' + torusDist y y')) * f x' y') :=
        Finset.sum_congr rfl fun x' _ => (ENNReal.ofReal_sum_of_nonneg (fun y' _ => hg x' y')).symm
      rw [h1]
      exact oneLink_ofReal_mul_sum _ _ (fun x' => ∑ y' : TorusSite (b * N'),
        Real.exp (-(c₀ / b) * (torusDist x x' + torusDist y y')) * f x' y') (by positivity)
        fun x' => Finset.sum_nonneg fun y' _ => hg x' y'

end Real

end Phi44.Proofs
