module

public import SigmaModel.Statements.Stable.Cone
public import SigmaModel.Proofs.Stable.Cone.Quadratic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-!
# RotorConePairing

The closed-cone polarization bound from the positive semidefinite remainder
in L6474–L6477. The discriminant argument follows `S1415.form_nonneg_on_cone`
from the project's survey of stable polynomials.
-/

public section

open MvPolynomial

namespace SigmaModel

private theorem bilinear_nonneg {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    {E x y : W} (hR : ∀ z, B z z ≤ B E z ^ 2)
    (hx : 0 ≤ B x x) (hy : 0 ≤ B y y) (hxE : 0 ≤ B E x) (hyE : 0 ≤ B E y) :
    0 ≤ B x y := by
  have hq (s : ℝ) :
      0 ≤ (B E y ^ 2 - B y y) * (s * s) +
        (2 * (B E x * B E y - B x y)) * s + (B E x ^ 2 - B x x) := by
    have h := hR (x + s • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    rw [hs y x] at h
    nlinarith only [h]
  have hdisc := discrim_le_zero hq
  rw [discrim] at hdisc
  have h₁ : (B E x * B E y - B x y) ^ 2 ≤ (B E x ^ 2 - B x x) * (B E y ^ 2 - B y y) := by
    nlinarith only [hdisc]
  have h₂ : (B E x ^ 2 - B x x) * (B E y ^ 2 - B y y) ≤ (B E x * B E y) ^ 2 := by
    calc
      _ ≤ B E x ^ 2 * (B E y ^ 2 - B y y) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ hx) (sub_nonneg.mpr (hR y))
      _ ≤ B E x ^ 2 * B E y ^ 2 := mul_le_mul_of_nonneg_left (sub_le_self _ hy) (sq_nonneg _)
      _ = _ := by ring
  by_contra! hneg
  nlinarith only [h₁.trans h₂, mul_nonneg hxE hyE,
    mul_pos (neg_pos.mpr hneg) (neg_pos.mpr hneg),
    mul_nonneg (mul_nonneg hxE hyE) (neg_pos.mpr hneg).le]

theorem RotorConePairing.proof : RotorConePairing.Stmt := by
  intro d V G hG x hx y hy
  obtain ⟨hhom, _, hR, hsign⟩ := hG
  obtain ⟨B, hs, hd⟩ := RotorCone.exists_bilinear hhom
  simp only [RotorCone.polar_eq hs hd, ← hd] at hR hsign ⊢
  exact bilinear_nonneg B hs hR (hsign x hx).1 (hsign y hy).1 (hsign x hx).2 (hsign y hy).2

end SigmaModel
