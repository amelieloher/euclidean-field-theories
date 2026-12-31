module

public import SigmaModel.Defs.Spin.Auxiliary
import Mathlib.Tactic.Ring

/-!
# Gaussian quadratic for SpinActionExpansion

The cancellation modulo an output-only term in L3324 and L3472–L3474 is
the scalar product identity for the kinetic form and the observation average.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

private theorem coordinate_inner_sum (H : X → X → ℝ) (u : X → Amb n) :
    (∑ i : X × Fin n, ∑ j : X × Fin n,
        u i.1 i.2 * spinCovCoords n H i j * u j.1 j.2) =
      ∑ x, ∑ z, H x z * inner ℝ (u x) (u z) := by
  classical
  simp only [Fintype.sum_prod_type, spinCovCoords, mul_ite, ite_mul, mul_zero, zero_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => ite_eq_right (Ne.symm hk))
    (fun hj => (hj (Finset.mem_univ j)).elim), ite_eq_left rfl]
  ring

private theorem coordinate_average_sum (Q : Y → X → ℝ) (u : X → Amb n) (w : Y → Amb n) :
    (∑ i : X × Fin n, u i.1 i.2 * ∑ y, Q y i.1 * w y i.2) =
      ∑ y, inner ℝ (∑ x, Q y x • u x) (w y) := by
  simp_rw [sum_inner, real_inner_smul_left]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  calc
    _ = ∑ x, ∑ y, ∑ j : Fin n, u x j * (Q y x * w y j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ j : Fin n, u x j * (Q y x * w y j) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

private theorem gram_avg_sum (Q : Y → X → ℝ) (u : X → Amb n) :
    (∑ x, ∑ z, kerMul (kerT Q) Q x z * inner ℝ (u x) (u z)) =
      ∑ y, ‖∑ x, Q y x • u x‖ ^ 2 := by
  simp only [kerMul, kerT, tsum_fintype, Finset.sum_mul, ← real_inner_self_eq_norm_sq,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  calc
    _ = ∑ x, ∑ y, ∑ z, Q y x * Q y z * inner ℝ (u x) (u z) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ z, Q y x * Q y z * inner ℝ (u x) (u z) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun z _ => by rw [real_inner_comm (u z) (u x)]; ring

/-- In ambient tangent coordinates the Gaussian action is the leading energy,
with the square of the output field subtracted. -/
theorem gaussian_quadratic (K : X → X → ℝ) (Q : Y → X → ℝ)
    (u : X → Amb n) (w : Y → Amb n) :
    spinChartQuadratic (spinCovCoords n (fun x z => K x z + kerMul (kerT Q) Q x z))
      (fun i => ∑ y, Q y i.1 * w y i.2) (fun i => u i.1 i.2) =
        (∑ x, ∑ z, K x z * inner ℝ (u x) (u z)) / 2 +
        (∑ y, ‖(∑ x, Q y x • u x) - w y‖ ^ 2) / 2 -
        (∑ y, ‖w y‖ ^ 2) / 2 := by
  rw [spinChartQuadratic, coordinate_inner_sum, coordinate_average_sum]
  simp only [add_mul, Finset.sum_add_distrib, gram_avg_sum, norm_sub_sq_real,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end

end SigmaModel.SpinActionExpansion
