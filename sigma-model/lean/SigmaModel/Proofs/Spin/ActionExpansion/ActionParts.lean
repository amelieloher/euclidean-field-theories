module

public import SigmaModel.Defs.Spin.Auxiliary
import Mathlib.Tactic.Ring

/-!
# Action splitting for SpinActionExpansion

L3254–L3260 and L3477 separate the kinetic term and the finite-degree
polynomials. The smooth remainder contributes its value difference.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

def kineticPart {n : ℕ} (σ b : ℝ) (κ : Lattice → ℝ) (x : Lattice)
    (q : Config Lattice n) : ℝ :=
  b / 2 * ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z *
    inner ℝ (q x : Amb n) (q (x + z))

def polyPart {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ) (x : Lattice)
    (q : Config Lattice n) : ℝ :=
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
    ∑' v : Fin p.2 → Site 0 0 × Site 0 0,
      if (∑ j, (euclNorm (toLattice (v j).1) + euclNorm (toLattice (v j).2))) ≤ σ ^ 5 then
        K.poly i p.1 p.2 v * polyTermOn K.sym v (toPlane x) (fun y => q (toLattice y))
      else 0

private theorem tangent_align {n : ℕ} (e : Sph n) (x y : Site 0 0) :
    tangAt (fun _ => e) x y = 0 := by
  simp [tangAt, tang]

private theorem polyTermOn_align {n h : ℕ} (hh : h ≠ 0) (e : Sph n)
    (sym : Finset (Bool × Bool × Bool)) (r : Fin h → Site 0 0 × Site 0 0)
    (x : Site 0 0) : polyTermOn sym r x (fun _ => e) = 0 := by
  have hunit : unitSquare (fun _ => e) x = 0 := by
    simp [unitSquare, tangent_align]
  have prod_zero : (∏ _j : Fin h, (0 : ℝ)) = 0 := by simp [hh]
  simp [polyTermOn, tangent_align, prod_zero, hunit]

theorem polyPart_align {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ) (x : Lattice)
    (e : Sph n) : polyPart K i σ b x (fun _ => e) = 0 := by
  unfold polyPart
  apply Finset.sum_eq_zero
  intro p hp
  have hh : p.2 ≠ 0 := by
    rcases p with ⟨a, h⟩
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    omega
  have ht (v : Fin p.2 → Site 0 0 × Site 0 0) :
      (if (∑ j, (euclNorm (toLattice (v j).1) + euclNorm (toLattice (v j).2))) ≤ σ ^ 5 then
        K.poly i p.1 p.2 v * polyTermOn K.sym v (toPlane x) (fun _ => e) else 0) = 0 := by
    simp [polyTermOn_align hh]
  simp [ht]

theorem spinActionFold_difference {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ)
    (R : (spinActionPatch σ 0 → Amb n) → ℝ) (q : Config G n) (e : Sph n) :
    let A := fun x p => spinActionMain K i σ b κ x p + spinActionTranslate R x p
    spinActionFold T A q - spinActionFold T A (fun _ => e) =
      (spinActionFold T (kineticPart σ b κ) q -
        spinActionFold T (kineticPart σ b κ) (fun _ => e)) +
      spinActionFold T (polyPart K i σ b) q +
      (spinActionFold T (spinActionTranslate R) q -
        spinActionFold T (spinActionTranslate R) (fun _ => e)) := by
  intro A
  have he : A = fun x p => kineticPart σ b κ x p + polyPart K i σ b x p +
      spinActionTranslate R x p := rfl
  rw [he]
  simp only [spinActionFold, Finset.sum_add_distrib, polyPart_align, add_zero]
  ring

end

end SigmaModel.SpinActionExpansion
