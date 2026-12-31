module

public import SigmaModel.Defs.FieldLimit.Basic

/-! # l.field.coupling and u.s1719.fdd (L8170–L8237) -/

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace SigmaModel

noncomputable section

/-- The real smooth test families of L8171 and L8251–L8252. -/
def IsFieldProfiles {J : ℕ} (A K : ℝ) (f : Fin J → E2 → ℝ) : Prop :=
  1 ≤ J ∧ 1 ≤ K ∧ (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) ∧
    (∀ j x, f j x ≠ 0 → ∀ i, |x i| ≤ A) ∧
    ∀ j i, i ≤ 10 → ∀ x, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ K

/-- Euclidean vector of spin profile samples, with one possibly different time per test. -/
def fieldSpinSamples {n R J : ℕ} (β r B : ℝ) (h : E2 → ℝ)
    (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ)
    (q : ℝ≥0 → Config (Site R R) n) : EuclideanSpace ℝ (Fin J × Fin n) :=
  WithLp.toLp 2 fun ij => fieldAnchoredValue β r B h (f ij.1) q (τ ij.1) ij.2

/-- The limit samples on the supplied white-noise space. -/
def fieldLimitSamples {n J : ℕ} {Ω : Type*} (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (h : E2 → ℝ)
    (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ) (o : Ω) : EuclideanSpace ℝ (Fin J × Fin n) :=
  WithLp.toLp 2 fun ij => limitField E W h (τ ij.1) (f ij.1) o ij.2

/-- The target bracket on the finite window, L8208. -/
def fieldTargetBracket {n J : ℕ} (E : Amb n) (h : E2 → ℝ) (f : Fin J → E2 → ℝ)
    (τ : Fin J → ℝ) (u : ℝ) : Matrix (Fin J × Fin n) (Fin J × Fin n) ℝ :=
  Matrix.of fun i j => 2 * mobProjection E i.2 j.2 *
    ∫ x, limitKernel h (τ i.1) (f i.1) (u, x) * limitKernel h (τ j.1) (f j.1) (u, x)

/-- The cost in L8173–L8174. -/
def fieldCouplingCost (m S K : ℝ) (J : ℕ) : ℝ :=
  K * (Real.sqrt J * (Real.log (2 * m) / Real.sqrt S + S ^ 5 / m) +
    (J : ℝ) ^ (5 / 4 : ℝ) * S ^ (9 / 2 : ℝ) / Real.sqrt m)

end

end SigmaModel
