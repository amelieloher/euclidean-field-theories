module

public import KPZ.Proofs.Sec05.Contacts.HeatFactor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Products of the planar heat subsolutions

For an operator that acts separately in each planar coordinate, the product
is a heat subsolution because all factors are nonnegative.
-/

open Filter InnerProductSpace Laplacian Metric Set
open scoped Topology

namespace KPZ.Contacts

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The diagonal diffusion on a finite product of planes. -/
@[expose] public noncomputable def contactPiDiffusion (α : J → ℝ)
    (F : (J → Plane) → ℝ) (x : J → Plane) : ℝ :=
  ∑ j, α j * Δ (fun z : Plane => F (Function.update x j z)) (x j)

/-- Product of the local comparison kernels. -/
@[expose] public noncomputable def contactHeatProduct (α : J → ℝ) (C t : ℝ)
    (x y : J → Plane) : ℝ :=
  ∏ j, contactHeatFactor (α j) C t (x j) (y j)

private theorem factor_nonneg {α C t : ℝ} (hα : 0 < α) (ht : 0 < t) (x y : Plane) :
    0 ≤ contactHeatFactor α C t x y := by
  unfold contactHeatFactor heatKernel
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (contactHeatCutoff_nonneg _) (by positivity))

private theorem factor_smooth (α C t : ℝ) (y : Plane) :
    ContDiff ℝ 2 (fun x => contactHeatFactor α C t x y) := by
  unfold contactHeatFactor heatKernel
  have hc : ContDiff ℝ 2 (fun x : Plane => ‖x - y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (by fun_prop)
  exact contDiff_const.mul (contactHeatCutoff_smooth.mul (contDiff_const.mul (hc.neg.div_const _).exp))

private theorem contactHeatProduct_slice (α : J → ℝ) (C t : ℝ) (x y : J → Plane) (j : J) :
    (fun z : Plane => contactHeatProduct α C t (Function.update x j z) y) =
      fun z => (∏ i ∈ Finset.univ.erase j, contactHeatFactor (α i) C t (x i) (y i)) *
        contactHeatFactor (α j) C t z (y j) := by
  funext z
  unfold contactHeatProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The product is a subsolution with diffusivity `α j` in the `j`-th plane. -/
public theorem contactHeatProduct_derivative {α : J → ℝ} (hα : ∀ j, 0 < α j)
    {C t : ℝ} (ht : 0 < t)
    (hC : ∀ x : Plane, ‖x‖ < 3 / 4 → -C * contactHeatCutoff x ≤ Δ contactHeatCutoff x)
    {x y : J → Plane} (hx : ∀ j, ‖x j‖ < 3 / 4) (hy : ∀ j, ‖y j‖ ≤ 9 / 16) :
    ∃ D : ℝ, HasDerivAt (fun s => contactHeatProduct α C s x y) D t ∧
      D ≤ contactPiDiffusion α (fun z => contactHeatProduct α C t z y) x := by
  choose D hD hle using fun j => contactHeatFactor_derivative (hα j) ht hC (hx j) (hy j)
  let W (j : J) := ∏ i ∈ Finset.univ.erase j, contactHeatFactor (α i) C t (x i) (y i)
  let V (j : J) := Δ (fun z => contactHeatFactor (α j) C t z (y j)) (x j)
  have he (j : J) : Δ (fun z => contactHeatProduct α C t (Function.update x j z) y) (x j) =
      W j * V j := by
    rw [contactHeatProduct_slice]
    exact InnerProductSpace.laplacian_smul (W j) (factor_smooth (α j) C t (y j)).contDiffAt
  have hh (j : J) : 0 ≤ W j :=
    Finset.prod_nonneg fun i _ => factor_nonneg (hα i) ht _ _
  refine ⟨∑ j, W j * D j, ?_, ?_⟩
  · have hd := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => hD j)
    simpa only [contactHeatProduct, W, smul_eq_mul] using hd
  · unfold contactPiDiffusion
    simp only [he]
    exact Finset.sum_le_sum fun j _ =>
      (mul_le_mul_of_nonneg_left (hle j) (hh j)).trans_eq (mul_left_comm _ _ _)

omit [DecidableEq J] in
/-- The product factor vanishes when any coordinate is on its lateral boundary. -/
public theorem contactHeatProduct_zero_of_wall (α : J → ℝ) (C t : ℝ) (x y : J → Plane)
    {j : J} (hj : ‖x j‖ = 3 / 4) : contactHeatProduct α C t x y = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp only [contactHeatFactor, contactHeatCutoff_eq_zero hj, zero_mul, mul_zero]

omit [DecidableEq J] in
/-- The kernel is jointly twice differentiable for positive time. -/
public theorem contactHeatProduct_contDiffOn {α : J → ℝ} (hα : ∀ j, 0 < α j) (C : ℝ) :
    ContDiffOn ℝ 2 (fun p : (ℝ × (J → Plane)) × (J → Plane) =>
      contactHeatProduct α C p.1.1 p.1.2 p.2)
      ((Ioi 0 ×ˢ univ) ×ˢ univ) := by
  let S : Set ((ℝ × (J → Plane)) × (J → Plane)) := (Ioi 0 ×ˢ univ) ×ˢ univ
  unfold contactHeatProduct
  apply contDiffOn_prod
  intro j _
  unfold contactHeatFactor heatKernel
  have ht (p : (ℝ × (J → Plane)) × (J → Plane)) (hp : p ∈ S) : 0 < p.1.1 := hp.1.1
  have hx : ContDiff ℝ 2 (fun p : (ℝ × (J → Plane)) × (J → Plane) => p.1.2 j) := by fun_prop
  have hy : ContDiff ℝ 2 (fun p : (ℝ × (J → Plane)) × (J → Plane) => p.2 j) := by fun_prop
  have hd : ContDiff ℝ 2 (fun p : (ℝ × (J → Plane)) × (J → Plane) =>
      ‖p.1.2 j - p.2 j‖ ^ 2) := (contDiff_norm_sq ℝ).comp (hx.sub hy)
  have hc : ContDiff ℝ 2 (fun p : (ℝ × (J → Plane)) × (J → Plane) =>
      2 * α j * p.1.1) := by fun_prop
  apply (by fun_prop : ContDiffOn ℝ 2 (fun p : (ℝ × (J → Plane)) × (J → Plane) =>
    Real.exp (-(α j * C) * p.1.1)) S).mul
  apply (contactHeatCutoff_smooth.comp hx).contDiffOn.mul
  refine ((contDiffOn_const.mul hc.contDiffOn).inv ?_).mul
    ((hd.contDiffOn.neg.div (contDiffOn_const.mul hc.contDiffOn) ?_).exp)
  · intro p hp
    have := ht p hp
    have := hα j
    positivity
  · intro p hp
    have := ht p hp
    have := hα j
    positivity

end KPZ.Contacts
