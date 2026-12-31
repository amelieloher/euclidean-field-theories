module

public import Phi44.Defs.S7b.TransportedForm
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Recursion and positivity of the transported forms

Equation e.transport, used at paper line 3870, specifies a form for
any supplied family of links. Its integrability is supplied by the
regularity hypothesis once the recursion has been constructed.
-/

open Filter MeasureTheory Finset Matrix
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private noncomputable def metricTransportIter (H : ChainEnergy b N) (J : ChainTransfer b N) :
    (k d : ℕ) → TorusField (chainSide b N d) → Matrix (TorusSite (chainSide b N d))
      (TorusSite (chainSide b N d)) ℝ
  | 0, _ => fun _ => 1
  | k + 1, d => fun s => Matrix.of fun y z =>
      ((b : ℝ) ^ 2)⁻¹ * ∫ φ, ((J d s φ)ᵀ * metricTransportIter H J k (d + 1) φ * J d s φ) y z
        ∂conditionalLaw b (H (d + 1)) s

/-- This recursion keeps the supplied links fixed. -/
public noncomputable def metricTransportForm (n : ℕ)
    (H : ChainEnergy b N) (J : ChainTransfer b N) : ChainForm b N :=
  fun d => metricTransportIter H J (n - d) d

/-- The recursion satisfies the two equations of e.transport. -/
public theorem metric_transportForm_spec (n : ℕ) (H : ChainEnergy b N) (J : ChainTransfer b N) :
    IsTransportedForm n H J (metricTransportForm n H J) := by
  constructor
  · intro φ
    simp only [metricTransportForm, Nat.sub_self, metricTransportIter]
  · intro d hd φ y z
    let k := n - (d + 1)
    have he : n - d = k + 1 := by dsimp [k]; omega
    change metricTransportIter H J (n - d) d φ y z = _
    rw [he]
    rfl

/-- Symmetry and nonnegativity propagate through a step. Each quadratic
form is the integral of a nonnegative integrable function. -/
public theorem metric_transport_step_positive {n d : ℕ} (hd : d < n)
    (H : ChainEnergy b N) (J : ChainTransfer b N) (Q : ChainForm b N)
    (hQ : IsTransportedForm n H J Q)
    (hInt : ∀ s y z, Integrable (fun φ => ((J d s φ)ᵀ * Q (d + 1) φ * J d s φ) y z)
      (conditionalLaw b (H (d + 1)) s))
    (hprev : ∀ φ, (Q (d + 1) φ).IsSymm ∧ FormLE 0 (Q (d + 1) φ))
    (s : TorusField (chainSide b N d)) :
    (Q d s).IsSymm ∧ FormLE 0 (Q d s) := by
  let A := fun φ => (J d s φ)ᵀ * Q (d + 1) φ * J d s φ
  have ha (φ) : (A φ).IsSymm := by
    change (A φ)ᵀ = A φ
    simp only [A, transpose_mul, transpose_transpose, (hprev φ).1.eq, Matrix.mul_assoc]
  constructor
  · change (Q d s)ᵀ = Q d s
    ext x y
    rw [transpose_apply, hQ.step d hd s y x, hQ.step d hd s x y]
    have he (φ) : A φ y x = A φ x y := (ha φ).apply x y
    change ((b : ℝ) ^ 2)⁻¹ * (∫ φ, A φ y x ∂conditionalLaw b (H (d + 1)) s) =
      ((b : ℝ) ^ 2)⁻¹ * (∫ φ, A φ x y ∂conditionalLaw b (H (d + 1)) s)
    simp_rw [he]
  · intro v
    rw [zero_mulVec, dotProduct_zero]
    have hpos (φ) : 0 ≤ v ⬝ᵥ (A φ *ᵥ v) := by
      have hh := (hprev φ).2 (J d s φ *ᵥ v)
      rw [zero_mulVec, dotProduct_zero] at hh
      simp only [A, ← mulVec_mulVec, dotProduct_transpose_mulVec]
      rwa [dotProduct_comm]
    have hsum : v ⬝ᵥ (Q d s *ᵥ v) = ((b : ℝ) ^ 2)⁻¹ *
        ∫ φ, v ⬝ᵥ (A φ *ᵥ v) ∂conditionalLaw b (H (d + 1)) s := by
      simp only [dot_mulVec_eq_sum_sum]
      have hi (x y) : Integrable (fun φ => v x * A φ x y * v y)
          (conditionalLaw b (H (d + 1)) s) := ((hInt s x y).const_mul _).mul_const _
      rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hi x y))]
      simp_rw [integral_finsetSum _ (fun x _ => hi x _), integral_mul_const, integral_const_mul,
        hQ.step d hd s, mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
        change v x * (((b : ℝ) ^ 2)⁻¹ * ∫ φ, A φ x y ∂conditionalLaw b (H (d + 1)) s) * v y = _
        ring
    rw [hsum]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg hpos)

/-- Positivity of every form along the chain by backward-depth induction. -/
public theorem metric_transport_positive {n : ℕ}
    (H : ChainEnergy b N) (J : ChainTransfer b N) (Q : ChainForm b N)
    (hQ : IsTransportedForm n H J Q)
    (hInt : ∀ d < n, ∀ s y z, Integrable (fun φ => ((J d s φ)ᵀ * Q (d + 1) φ * J d s φ) y z)
      (conditionalLaw b (H (d + 1)) s)) :
    ∀ d ≤ n, ∀ s, (Q d s).IsSymm ∧ FormLE 0 (Q d s) := by
  have hi : ∀ k d : ℕ, d + k = n → ∀ s, (Q d s).IsSymm ∧ FormLE 0 (Q d s) := by
    intro k
    induction k with
    | zero =>
      intro d he s
      have hh : d = n := by omega
      subst d
      rw [hQ.base]
      refine ⟨Matrix.isSymm_one, fun v => ?_⟩
      rw [zero_mulVec, dotProduct_zero, one_mulVec]
      simp only [dotProduct, ← sq]
      exact sum_nonneg fun _ _ => sq_nonneg _
    | succ k ih =>
      intro d he
      have hd : d < n := by omega
      exact metric_transport_step_positive hd H J Q hQ (hInt d hd) (ih (d + 1) (by omega))
  intro d hd
  exact hi (n - d) d (by omega)

end Phi44.Proofs
