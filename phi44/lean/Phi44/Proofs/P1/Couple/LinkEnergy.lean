module

public import Phi44.Statements.S1011.OneLink
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Completing the square for the backward links

The conditional energy and the Gaussian reference in Step 1, paper
lines 3285–3291.
-/

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

private theorem tilted_add_constant {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (c : ℝ) :
    μ.tilted (fun x => f x + c) = μ.tilted f := by
  unfold Measure.tilted
  congr 1
  funext x
  have hZ : (∫ y, Real.exp (f y + c) ∂μ) = Real.exp c * ∫ y, Real.exp (f y) ∂μ := by
    simp_rw [Real.exp_add, mul_comm (Real.exp (f _)) (Real.exp c), integral_const_mul]
  rw [hZ, Real.exp_add, mul_comm (Real.exp (f x)), mul_div_mul_left _ _ (Real.exp_pos c).ne']

omit [DecidableEq X] in
private theorem gibbsLaw_energy_add_constant (H : (X → ℝ) → ℝ) (c : ℝ) :
    gibbsLaw (fun x => H x + c) = gibbsLaw H := by
  simp only [gibbsLaw, neg_add, tilted_add_constant]

omit [DecidableEq X] in
private theorem hasGibbsDensity_energy_add_constant (H : (X → ℝ) → ℝ) (c : ℝ) :
    HasGibbsDensity (fun x => H x + c) ↔ HasGibbsDensity H := by
  simp only [hasGibbsDensity_iff_integrable, neg_add, Real.exp_add]
  exact ⟨fun h => by
    have hh := h.mul_const (Real.exp (-c))⁻¹
    simpa only [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one] using hh,
    fun h => h.mul_const _⟩

omit [DecidableEq X] in
private theorem quadratic_center (P : Matrix X X ℝ) (hP : Pᵀ = P) (x a : X → ℝ) :
    (x - a) ⬝ᵥ (P *ᵥ (x - a)) =
      x ⬝ᵥ (P *ᵥ x) - 2 * (x ⬝ᵥ (P *ᵥ a)) + a ⬝ᵥ (P *ᵥ a) := by
  have hcross : a ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP, dotProduct_comm]
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross]
  ring

/-- The non-Gaussian part of the unconditioned energy is unchanged when the
Gaussian precision is augmented by `Tᵀ * T` and its mean is shifted. -/
public theorem coupling_block_link_energy (C S : Matrix X X ℝ) (T : Matrix Y X ℝ)
    (hS : (S⁻¹)ᵀ = S⁻¹) (hprec : S⁻¹ = C⁻¹ + Tᵀ * T)
    (H : (X → ℝ) → ℝ) (y : Y → ℝ)
    (a : X → ℝ) (ha : S⁻¹ *ᵥ a = Tᵀ *ᵥ y) :
    let V := fun x => H x - 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))
    let W := fun x => H x + 1 / 2 * ∑ z, ((T *ᵥ x) z - y z) ^ 2
    linkLaw S V a = gibbsLaw W ∧
      (HasGibbsDensity (fun x => 1 / 2 * ((x - a) ⬝ᵥ (S⁻¹ *ᵥ (x - a))) + V x) ↔
        HasGibbsDensity W) := by
  dsimp only
  let c := 1 / 2 * (a ⬝ᵥ (S⁻¹ *ᵥ a) - y ⬝ᵥ y)
  have he (x : X → ℝ) :
      1 / 2 * ((x - a) ⬝ᵥ (S⁻¹ *ᵥ (x - a))) +
          (H x - 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))) =
        (H x + 1 / 2 * ∑ z, ((T *ᵥ x) z - y z) ^ 2) + c := by
    have hadj (u : Y → ℝ) : x ⬝ᵥ (Tᵀ *ᵥ u) = (T *ᵥ x) ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hsq : (∑ z, ((T *ᵥ x) z - y z) ^ 2) = (T *ᵥ x - y) ⬝ᵥ (T *ᵥ x - y) := by
      simp only [dotProduct, Pi.sub_apply, pow_two]
    rw [quadratic_center _ hS, ha, hsq, hprec, Matrix.add_mulVec,
      dotProduct_add, ← Matrix.mulVec_mulVec, hadj, hadj, dotProduct_sub,
      sub_dotProduct, sub_dotProduct, dotProduct_comm y (T *ᵥ x)]
    dsimp only [c]
    rw [ha]
    ring
  simp only [linkLaw, he, gibbsLaw_energy_add_constant, hasGibbsDensity_energy_add_constant, and_self]

end Phi44.Proofs
