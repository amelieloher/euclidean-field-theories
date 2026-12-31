module

public import SigmaModel.Statements.Range.Bonds
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Finite lattice heat acting on vector-valued arrays, P2:L6391–6397. -/

public section

open Set

namespace SigmaModel.BondAverage

noncomputable section

variable {R : ℕ} [NeZero R]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The probability kernel for spatial heat. -/
@[expose] def kernel (t : ℝ) (y : Site R R) : ℝ :=
  relaxBondHeat t (fun x => if x = 0 then 1 else 0) y

/-- Spatial heat applied to a vector-valued site array. -/
@[expose] def heatRead (t : ℝ) (v : Site R R → E) (x : Site R R) : E :=
  ∑ y, kernel t y • v (x + y)

/-- The four displacements of the generator. -/
@[expose] def move (i : Fin 2 × Bool) : Site R R :=
  if i.2 then step R R i.1 else -step R R i.1

theorem heatRead_zero (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    (v : Site R R → E) (x : Site R R) :
    heatRead 0 v x = v x := by
  classical
  have h := (hk R hR 0 le_rfl (fun y => if y = 0 then 1 else 0)).2.2.2.1
  simp [heatRead, kernel, h]

/-- The finite Poisson kernel evolves every vector-valued array by the
sum of its four nearest-neighbour differences. -/
theorem heatRead_deriv (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    (v : Site R R → E) (x : Site R R) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => heatRead s v x)
      (∑ i : Fin 2 × Bool, (heatRead t v (x + move i) - heatRead t v x))
      (Ici 0) t := by
  classical
  have hp := (hk R hR t ht (fun y => if y = 0 then 1 else 0)).2.2.2.2
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun y _ =>
    (hp y).smul_const (v (x + y))
  convert h using 1
  · simp only [kernel, heatRead]
  · have shift (a : Site R R) :
        (∑ y, kernel t (y - a) • v (x + y)) = heatRead t v (x + a) := by
      rw [← Equiv.sum_comp (Equiv.addLeft a)]
      simp [heatRead, add_comm, add_left_comm]
    have shift' (a : Site R R) :
        (∑ y, kernel t (y + a) • v (x + y)) = heatRead t v (x - a) := by
      simpa [sub_eq_add_neg] using shift (-a)
    change _ = ∑ y, (-4 * (kernel t y -
      relaxBondAverage (kernel t) y)) • v (x + y)
    simp only [relaxBondAverage]
    have scal (y : Site R R) :
        -4 * (kernel t y -
          (∑ i : Fin 2, (kernel t (y + step R R i) +
            kernel t (y - step R R i))) / 4) =
          (∑ i : Fin 2, (kernel t (y + step R R i) +
            kernel t (y - step R R i))) - 4 * kernel t y := by ring
    simp_rw [scal, sub_smul, Finset.sum_smul, add_smul, mul_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (y : Site R R) (i : Fin 2) =>
        kernel t (y + step R R i) • v (x + y)),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (y : Site R R) (i : Fin 2) =>
          kernel t (y - step R R i) • v (x + y))]
    simp_rw [shift, shift']
    change _ = _ + _ - (4 : ℝ) • heatRead t v x
    simp [move, Fintype.sum_prod_type, Fin.sum_univ_two, sub_eq_add_neg]
    module

/-- The heat read of the vertical difference is the spin read with the
heat-evolved bond coefficients. -/
theorem heatRead_bond_eq (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (v : Site R R → E) :
    heatRead t (fun x => v x - v (x + step R R 1)) 0 =
      ∑ y, relaxBondHeat t (relaxBondF R) y • v y := by
  classical
  have hp := (hk R hR t ht (relaxBondF R)).2.1.2.2
  simp_rw [hp, relaxBondF, ← kernel.eq_def, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, sub_smul]
  simp only [sub_eq_zero]
  have h (x : Site R R) :
      (∑ y, if x - y = step R R 1 then kernel t y else 0) =
        kernel t (x - step R R 1) := by
    rw [Finset.sum_eq_single (x - step R R 1)]
    · simp
    · intro y _ hy
      have : x - y ≠ step R R 1 := by
        intro he
        apply hy
        exact (sub_eq_iff_eq_add.mp he ▸ by
          rw [add_sub_cancel_left])
      simp [this]
    · simp
  simp_rw [h]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [heatRead, smul_sub, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.addLeft (step R R 1))
    (fun y => kernel t (y - step R R 1) • v y)]
  simp [add_comm]

end

end SigmaModel.BondAverage
