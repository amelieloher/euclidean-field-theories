module

public import SigmaModel.Statements.Step.Poly

/-!
# Affine and mixed-term cancellation in the formal diagonal
L1972–L1981 and L6825–L6843. Both square symmetry groups give the cancellation
after the output coefficients have been symmetrised.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

/-- The linear and quadratic parts of the Newton polynomial, with real coefficients. -/
def linearPart (a : Fin 2 → ℝ) (r : Lattice) : ℝ :=
  (r 0 : ℝ) * a 0 + (r 1 : ℝ) * a 1

def quadraticPart (a b c : ℝ) (r : Lattice) : ℝ :=
  (r 0 : ℝ)^2 * a + (r 1 : ℝ)^2 * b + (r 0 : ℝ) * (r 1 : ℝ) * c

theorem symMap_apply (γ : Bool × Bool × Bool) (x : Lattice) :
    symMap γ x =
      ![(if γ.2.1 then -1 else 1) * (if γ.1 then x 1 else x 0),
        (if γ.2.2 then -1 else 1) * if γ.1 then x 0 else x 1] := by
  rcases γ with ⟨a,b,c⟩
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [symMap, toLattice, toPlane, sqMap, coordInt] <;> exact Int.cast_id

theorem sym_norm (γ : Bool × Bool × Bool) (r : Lattice) :
    euclNorm (symMap γ r) = euclNorm r := by
  rcases γ with ⟨a,b,c⟩
  rw [symMap_apply]
  cases a <;> cases b <;> cases c <;> simp [euclNorm, add_comm]

theorem norm_units (μ : Fin 2) : euclNorm (unitStep μ) = 1 := by
  fin_cases μ <;> simp [euclNorm, unitStep]

theorem sym_card_pos {sym : Finset (Bool × Bool × Bool)}
    (h : sym = turnCodes ∨ sym = Finset.univ) : 0 < (sym.card : ℝ) := by
  rcases h with rfl | rfl <;> norm_num [turnCodes, Fintype.card_prod]

/-- The symmetric outer coefficient of two linear parts annihilates the compensation. -/
theorem linear_cancel {sym : Finset (Bool × Bool × Bool)}
    (h : sym = turnCodes ∨ sym = Finset.univ)
    (a b : Fin 2 → ℝ) (r s : Lattice) :
    (sym.card : ℝ)⁻¹ * ∑ γ ∈ sym,
      (linearPart a (symMap γ r) * linearPart b (symMap γ s) +
       linearPart b (symMap γ r) * linearPart a (symMap γ s)) / 2 =
      ((r 0 : ℝ) * s 0 + (r 1 : ℝ) * s 1) *
        (∑ μ : Fin 2, (linearPart a (unitStep μ) * linearPart b (unitStep μ) +
          linearPart a (-unitStep μ) * linearPart b (-unitStep μ))) / 4 := by
  apply (eq_div_iff (by norm_num : (4 : ℝ) ≠ 0)).mpr
  rcases h with rfl | rfl
  · norm_num [turnCodes, linearPart, symMap_apply, Fin.sum_univ_two, unitStep,
      Pi.single_apply, Int.cast_mul]
    ring
  · norm_num [Fintype.sum_prod_type, linearPart, symMap_apply, Fin.sum_univ_two, unitStep,
      Pi.single_apply, Int.cast_mul]
    ring

/-- The mixed first and second order contribution is odd under the half turn. -/
theorem mixed_cancel {sym : Finset (Bool × Bool × Bool)}
    (h : sym = turnCodes ∨ sym = Finset.univ) (a : Fin 2 → ℝ)
    (b c d : ℝ) (r s : Lattice) :
    ∑ γ ∈ sym, linearPart a (symMap γ r) * quadraticPart b c d (symMap γ s) = 0 := by
  rcases h with rfl | rfl
  · simp [turnCodes, linearPart, quadraticPart, symMap_apply]
    ring
  · simp [Fintype.sum_prod_type, linearPart, quadraticPart, symMap_apply]
    ring

theorem mixed_unit_cancel (a : Fin 2 → ℝ) (b c d : ℝ) :
    ∑ μ : Fin 2, (linearPart a (unitStep μ) * quadraticPart b c d (unitStep μ) +
      linearPart a (-unitStep μ) * quadraticPart b c d (-unitStep μ)) = 0 := by
  norm_num [Fin.sum_univ_two, linearPart, quadraticPart, unitStep, Pi.single_apply]

end SigmaModel.FormalContraction
