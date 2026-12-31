module

public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S7b.Fresh.Covariance
import Phi44.Proofs.S7b.Fresh.Moment
import Phi44.Proofs.S7b.Fresh.Observable

/-!
# Changing the transfer entries in a fixed law

This is the finite-difference counterpart of the two expectation
terms of paper line 1604.
-/

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs.Fresh

variable {X Y : Type} [Fintype X] {μ : Measure (X → ℝ)}

omit [Fintype X] in
private theorem integral_triple {u q j : (X → ℝ) → ℝ}
    (hu : MemLp u 2 μ) (hq : MemLp q 2 μ) (hj : AEStronglyMeasurable j μ)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hu₀ : eLpNorm u 2 μ ≤ ENNReal.ofReal D)
    (hq₀ : eLpNorm q 2 μ ≤ ENNReal.ofReal A) (hj₀ : ∀ φ, |j φ| ≤ B) :
    Integrable (fun φ => u φ * q φ * j φ) μ ∧
    |∫ φ, u φ * q φ * j φ ∂μ| ≤ D * A * B := by
  have hn := lp_mul_bound hj hq.aestronglyMeasurable hB hj₀ hq₀
  have hm : MemLp (fun φ => j φ * q φ) 2 μ := memLp_iff.mpr (hn.trans_lt ENNReal.ofReal_lt_top)
  have he : (fun φ => u φ * q φ * j φ) = fun φ => u φ * (j φ * q φ) := funext fun _ => by ring
  rw [he]
  refine ⟨hu.integrable_mul hm, ?_⟩
  exact (abs_integral_mul_le hu hm hD (mul_nonneg hB hA) hu₀ hn).trans_eq (by ring)

/-- Bound the difference of the transported observables integrated under
the same measure. All summands are integrable. -/
public theorem transported_change_same_law {Q : (X → ℝ) → Matrix X X ℝ}
    {J₀ J₁ : (X → ℝ) → Matrix X Y ℝ}
    (hQ : ∀ x u, MemLp (fun φ => Q φ x u) 2 μ)
    (hJ₀ : ∀ x y, AEStronglyMeasurable (fun φ => J₀ φ x y) μ)
    (hJ₁ : ∀ x y, AEStronglyMeasurable (fun φ => J₁ φ x y) μ)
    (hU : ∀ x y, MemLp (fun φ => J₁ φ x y - J₀ φ x y) 2 μ)
    (A : X → X → ℝ) (B D : X → Y → ℝ)
    (hA : ∀ x u, 0 ≤ A x u) (hB : ∀ x y, 0 ≤ B x y) (hD : ∀ x y, 0 ≤ D x y)
    (hQa : ∀ x u, eLpNorm (fun φ => Q φ x u) 2 μ ≤ ENNReal.ofReal (A x u))
    (hJb₀ : ∀ φ x y, |J₀ φ x y| ≤ B x y) (hJb₁ : ∀ φ x y, |J₁ φ x y| ≤ B x y)
    (hUd : ∀ x y, eLpNorm (fun φ => J₁ φ x y - J₀ φ x y) 2 μ ≤ ENNReal.ofReal (D x y))
    (y z : Y) :
    |∫ φ, ((J₁ φ)ᵀ * Q φ * J₁ φ) y z - ((J₀ φ)ᵀ * Q φ * J₀ φ) y z ∂μ| ≤
      ∑ x, ∑ u, (D x y * A x u * B u z + B x y * A x u * D u z) := by
  let L (x u : X) (φ : X → ℝ) := (J₁ φ x y - J₀ φ x y) * Q φ x u * J₁ φ u z
  let R (x u : X) (φ : X → ℝ) := J₀ φ x y * Q φ x u * (J₁ φ u z - J₀ φ u z)
  have hL (x u : X) : Integrable (L x u) μ ∧ |∫ φ, L x u φ ∂μ| ≤ D x y * A x u * B u z :=
    integral_triple (hU x y) (hQ x u) (hJ₁ u z) (hA x u) (hB u z) (hD x y)
      (hUd x y) (hQa x u) (fun φ => hJb₁ φ u z)
  have hR (x u : X) : Integrable (R x u) μ ∧ |∫ φ, R x u φ ∂μ| ≤ B x y * A x u * D u z := by
    have he : R x u = fun φ => (J₁ φ u z - J₀ φ u z) * Q φ x u * J₀ φ x y :=
      funext fun _ => by dsimp [R]; ring
    rw [he]
    have h := integral_triple (hU u z) (hQ x u) (hJ₀ x y) (hA x u) (hB x y) (hD u z)
      (hUd u z) (hQa x u) (fun φ => hJb₀ φ x y)
    exact ⟨h.1, h.2.trans_eq (by ring)⟩
  simp_rw [transported_sub]
  change |∫ φ, ∑ x, ∑ u, (L x u φ + R x u φ) ∂μ| ≤ _
  have hsum (x : X) : Integrable (fun φ => ∑ u, (L x u φ + R x u φ)) μ :=
    integrable_finsetSum _ fun u _ => (hL x u).1.add (hR x u).1
  rw [integral_finsetSum (f := fun x φ => ∑ u, (L x u φ + R x u φ)) _ (fun x _ => hsum x)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [integral_finsetSum (f := fun u φ => L x u φ + R x u φ) _ (fun u _ => (hL x u).1.add (hR x u).1)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [integral_add (hL x u).1 (hR x u).1]
  exact (abs_add_le ..).trans (add_le_add (hL x u).2 (hR x u).2)

end Phi44.Proofs.Fresh
