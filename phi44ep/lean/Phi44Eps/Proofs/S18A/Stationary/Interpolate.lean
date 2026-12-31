module

public import Phi44Eps.Defs.S9.Chain
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The interpolation of a field from finitely many values

Paper `paper/phi44eps.tex`, lines 7775–7795. `interpolate b p h` is the field `x ↦ ∑_z b(x,z) h(p(z))`. If the increments of `h` over the support of `b` are small in `L²`, and the field itself is bounded in `L²`, then `h` is close to its
interpolation relative to a weight that is large far from the origin.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FrozenLimit

variable {X : Type} {ν : Measure (X → ℝ)}

variable {Z : Type} [Fintype Z]

/-- The field whose value at `x` is the combination `∑_z b(x,z) h(p(z))` of finitely many values of `h`. -/
@[expose] def interpolate (b : X → Z → ℝ) (p : Z → X) (h : X → ℝ) : X → ℝ := fun x => ∑ z, b x z * h (p z)

/-- The error of the interpolation in `L²`: near the origin it is an increment of the field, and far from it the weight is large. -/
theorem eLpNorm_sub_interpolate_le {b : X → Z → ℝ} {p : Z → X} (hb : ∀ x z, 0 ≤ b x z) (hb1 : ∀ x, ∑ z, b x z ≤ 1) {ω : X → ℝ} {B D θ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hs : ∀ x, eLpNorm (fun h : X → ℝ => h x) 2 ν ≤ .ofReal B)
    (hx : ∀ x, (∑ z, b x z = 1 ∧ (∀ z, b x z ≠ 0 → eLpNorm (fun h : X → ℝ => h x - h (p z)) 2 ν ≤ .ofReal D) ∧ D ≤ θ * ω x) ∨ 2 * B ≤ θ * ω x) (x : X) :
    eLpNorm (fun h : X → ℝ => h x - interpolate b p h x) 2 ν ≤ .ofReal (θ * ω x) := by
  have hsum {f : Z → (X → ℝ) → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : ∀ z, b x z ≠ 0 → eLpNorm (f z) 2 ν ≤ .ofReal A) : eLpNorm (∑ z, fun h => b x z * f z h) 2 ν ≤ .ofReal A := by
    refine (eLpNorm_sum_le one_le_two).trans ?_
    calc ∑ z, eLpNorm (fun h => b x z * f z h) 2 ν ≤ ∑ z, .ofReal (b x z * A) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h2 := eLpNorm_const_smul (b x z) (f z) 2 ν
          rw [Real.enorm_eq_ofReal (hb x z)] at h2
          rw [ENNReal.ofReal_mul (hb x z)]
          refine h2.trans_le ?_
          by_cases h0 : b x z = 0
          · simp [h0]
          · exact mul_le_mul_right (hf z h0) _
      _ = .ofReal ((∑ z, b x z) * A) := by rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (hb x z) hA, Finset.sum_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hA (hb1 x))
  rcases hx x with ⟨h1, h2, h3⟩ | h1
  · have e : (fun h : X → ℝ => h x - interpolate b p h x) = ∑ z, fun h => b x z * (h x - h (p z)) := by
      funext h
      simp only [interpolate, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
    rw [e]
    exact (hsum (f := fun z h => h x - h (p z)) hD h2).trans (ENNReal.ofReal_le_ofReal h3)
  · have e : (fun h : X → ℝ => h x - interpolate b p h x) = (fun h => h x) - ∑ z, fun h => b x z * h (p z) := by
      funext h
      simp only [interpolate, Pi.sub_apply, Finset.sum_apply]
    rw [e]
    refine (MeasureTheory.eLpNorm_sub_le one_le_two).trans ((add_le_add (hs x) (hsum (f := fun z h => h (p z)) hB fun z _ => hs (p z))).trans ?_)
    rw [← ENNReal.ofReal_add hB hB]
    exact ENNReal.ofReal_le_ofReal (by linarith only [h1])

end Phi44Eps.Proofs.FrozenLimit
