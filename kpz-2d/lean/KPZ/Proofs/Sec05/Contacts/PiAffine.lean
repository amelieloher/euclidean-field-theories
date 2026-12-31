module

public import KPZ.Proofs.Sec05.Contacts.Comparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Affine changes of a solution on the product domain

The ground state operator preserves constants. Shifts and multiplication by
a real scalar therefore preserve its classical equation.
-/

open Filter InnerProductSpace Laplacian Set
open scoped RealInnerProductSpace

namespace KPZ.Contacts

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The diagonal diffusion commutes with affine changes of values, omitting the constant. -/
private theorem contactPiDiffusion_affine (α : J → ℝ) (a b : ℝ)
    {f : (J → Plane) → ℝ} {x : J → Plane} (hf : ContDiffAt ℝ 2 f x) :
    contactPiDiffusion α (fun y => a + b * f y) x = b * contactPiDiffusion α f x := by
  unfold contactPiDiffusion
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let Y : Plane → J → Plane := fun z => Function.update x j z
  have he : Y (x j) = x := Function.update_eq_self _ _
  have hY : ContDiffAt ℝ 2 Y (x j) := (contact_update_smooth x j).contDiffAt
  have h : ContDiffAt ℝ 2 (b • (f ∘ Y)) (x j) :=
    ((he.symm ▸ hf).comp _ hY).const_smul b
  change α j * Δ ((fun _ : Plane => a) + b • (f ∘ Y)) (x j) =
    b * (α j * Δ (f ∘ Y) (x j))
  rw [(contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Plane => a) (x j)).laplacian_add h,
    laplacian_const, Pi.zero_apply, zero_add,
    laplacian_smul _ ((he.symm ▸ hf).comp _ hY), smul_eq_mul, mul_left_comm]

/-- The diagonal drift commutes with affine changes of values, omitting the constant. -/
private theorem contactPiDrift_affine (B : J → Plane) (a b : ℝ)
    {f : (J → Plane) → ℝ} {x : J → Plane} (hf : ContDiffAt ℝ 2 f x) :
    contactPiDrift B (fun y => a + b * f y) x = b * contactPiDrift B f x := by
  unfold contactPiDrift
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let Y : Plane → J → Plane := fun z => Function.update x j z
  have he : Y (x j) = x := Function.update_eq_self _ _
  have hY : ContDiffAt ℝ 2 Y (x j) := (contact_update_smooth x j).contDiffAt
  have h : ContDiffAt ℝ 2 (f ∘ Y) (x j) := (he.symm ▸ hf).comp _ hY
  have hg : gradient (fun z => a + b * (f ∘ Y) z) (x j) = b • gradient (f ∘ Y) (x j) := by
    apply (toDual ℝ Plane).injective
    simp only [toDual_gradient, map_smul]
    exact (((h.differentiableAt (by norm_num)).hasFDerivAt.const_mul b).const_add a).fderiv
  change ⟪B j, gradient (fun z => a + b * (f ∘ Y) z) (x j)⟫ =
    b * ⟪B j, gradient (f ∘ Y) (x j)⟫
  rw [hg, inner_smul_right]

/-- A classical solution of the product drift equation on an open cylinder. -/
@[expose] public def ContactPiSolution (α : J → ℝ) (B : (J → Plane) → J → Plane)
    (Q : Set ℝ) (S : Set (J → Plane)) (U : ℝ × (J → Plane) → ℝ) : Prop :=
  (∀ t ∈ Q, ContDiffOn ℝ 2 (fun y => U (t, y)) S) ∧
  ∀ t ∈ Q, ∀ x ∈ S, HasDerivAt (fun s => U (s, x))
    (contactPiDiffusion α (fun y => U (t, y)) x + contactPiDrift (B x) (fun y => U (t, y)) x) t

/-- Adding a constant and multiplying by a scalar preserve the classical equation. -/
public theorem contactPiSolution_affine {α : J → ℝ} {B : (J → Plane) → J → Plane}
    {Q : Set ℝ} {S : Set (J → Plane)} (hS : IsOpen S) {U : ℝ × (J → Plane) → ℝ}
    (hU : ContactPiSolution α B Q S U) (a b : ℝ) :
    ContactPiSolution α B Q S (fun q => a + b * U q) := by
  constructor
  · intro t ht
    exact contDiffOn_const.add (contDiffOn_const.mul (hU.1 t ht))
  · intro t ht x hx
    have hc := (hU.1 t ht).contDiffAt (hS.mem_nhds hx)
    simp only [contactPiDiffusion_affine α a b hc, contactPiDrift_affine (B x) a b hc, ← mul_add]
    exact ((hU.2 t ht x hx).const_mul b).const_add a

end KPZ.Contacts
