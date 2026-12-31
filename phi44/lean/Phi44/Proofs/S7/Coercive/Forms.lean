module

public import Phi44.Defs.S7.Capacity
import Mathlib.Tactic.Linarith

/-! # Quadratic forms used in the proof of Lemma 7.6. -/

open Finset Matrix
open scoped Matrix

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι]

/-- The counting quadratic form of a matrix. -/
@[expose] public noncomputable def coerciveQ (A : Matrix ι ι ℝ) (f : ι → ℝ) : ℝ :=
  f ⬝ᵥ (A *ᵥ f)

public theorem coercive_qadd (A B : Matrix ι ι ℝ) (f : ι → ℝ) :
    coerciveQ (A + B) f = coerciveQ A f + coerciveQ B f := by
  simp only [coerciveQ, add_mulVec, dotProduct_add]

public theorem coercive_qsub (A B : Matrix ι ι ℝ) (f : ι → ℝ) :
    coerciveQ (A - B) f = coerciveQ A f - coerciveQ B f := by
  simp only [coerciveQ, sub_mulVec, dotProduct_sub]

public theorem coercive_qsmul (a : ℝ) (A : Matrix ι ι ℝ) (f : ι → ℝ) :
    coerciveQ (a • A) f = a * coerciveQ A f := by
  simp only [coerciveQ, smul_mulVec, dotProduct_smul, smul_eq_mul]

public theorem coercive_qone [DecidableEq ι] (f : ι → ℝ) :
    coerciveQ (1 : Matrix ι ι ℝ) f = ∑ x, f x ^ 2 := by
  simp only [coerciveQ, one_mulVec, dotProduct, pow_two]

public theorem coercive_qdiag [DecidableEq ι] (w f : ι → ℝ) :
    coerciveQ (diagonal w) f = ∑ x, w x * f x ^ 2 := by
  simp only [coerciveQ, mulVec_diagonal, dotProduct]
  exact sum_congr rfl fun x _ => by ring

/-- The screened Dirichlet form from line 972. -/
@[expose] public noncomputable def coerciveEnergy {N : ℕ} [NeZero N] (b : ℕ) (f : TorusField N) : ℝ :=
  coerciveQ (-laplacian N + ((b : ℝ) ^ 2)⁻¹ • 1) f

/-- The mass term in the screened form. -/
@[expose] public noncomputable def coerciveMass {N : ℕ} [NeZero N] (b : ℕ) (f : TorusField N) : ℝ :=
  ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2

/-- The Hardy term in line 999. -/
@[expose] public noncomputable def coerciveHardy {N : ℕ} [NeZero N] (o : TorusSite N)
    (f : TorusField N) : ℝ :=
  ∑ x, f x ^ 2 / (1 + torusDist x o) ^ 2

public theorem coercive_energy_eq {N : ℕ} [NeZero N] (b : ℕ) (f : TorusField N) :
    coerciveEnergy b f = coerciveQ (-laplacian N) f + coerciveMass b f := by
  rw [coerciveEnergy, coerciveMass, coercive_qadd, coercive_qsmul, coercive_qone]

private theorem directional {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) :
    (∑ x, f x * (2 * f x - f (x + a) - f (x - a))) = ∑ x, (f (x + a) - f x) ^ 2 := by
  have hsq : (∑ x, f (x + a) ^ 2) = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => f x ^ 2)
  have hc : (∑ x, f x * f (x - a)) = ∑ x, f x * f (x + a) := by
    calc
      _ = ∑ x, f (x + a) * f ((x + a) - a) :=
        (Equiv.sum_comp (Equiv.addRight a) (fun x => f x * f (x - a))).symm
      _ = _ := by simp only [add_sub_cancel_right, mul_comm (f (_ + a))]
  have hl (x : TorusSite N) : f x * (2 * f x - f (x + a) - f (x - a)) =
      2 * f x ^ 2 - f x * f (x + a) - f x * f (x - a) := by ring
  have hr (x : TorusSite N) : (f (x + a) - f x) ^ 2 =
      f (x + a) ^ 2 + f x ^ 2 - 2 * (f x * f (x + a)) := by ring
  simp_rw [hl, hr, sum_sub_distrib, sum_add_distrib, ← mul_sum, hsq, hc]
  ring

public theorem coercive_laplacian_nonneg {N : ℕ} [NeZero N] (f : TorusField N) :
    0 ≤ coerciveQ (-laplacian N) f := by
  have h : coerciveQ (-laplacian N) f = ∑ k : Fin 4, ∑ x, (f (x + unitSite k) - f x) ^ 2 := by
    simp only [coerciveQ, dotProduct, neg_mulVec, Pi.neg_apply, laplacian_mulVec_apply]
    simp_rw [← sum_neg_distrib, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← directional f (unitSite k)]
    exact sum_congr rfl fun x _ => by ring
  rw [h]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

public theorem coercive_mass_nonneg {N : ℕ} [NeZero N] (b : ℕ) (f : TorusField N) :
    0 ≤ coerciveMass b f :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

public theorem coercive_energy_nonneg {N : ℕ} [NeZero N] (b : ℕ) (f : TorusField N) :
    0 ≤ coerciveEnergy b f := by
  rw [coercive_energy_eq]
  exact add_nonneg (coercive_laplacian_nonneg f) (coercive_mass_nonneg b f)

public theorem coercive_hardy_nonneg {N : ℕ} [NeZero N] (o : TorusSite N) (f : TorusField N) :
    0 ≤ coerciveHardy o f := sum_nonneg fun _ _ => by positivity

end Phi44.Proofs
