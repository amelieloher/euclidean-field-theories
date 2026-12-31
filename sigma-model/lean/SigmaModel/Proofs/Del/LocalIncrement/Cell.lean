module

public import SigmaModel.Statements.Del.RefinementPieces
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The affine interpolant in an open cell, for `DelLocalIncrement` (P2:L4461–4480)

The formula of `Del.affineField` inside one lattice cell, and the fact that almost every point
is off the grid lines and the diagonals.
-/

@[expose] public section

namespace SigmaModel.DelLocalIncrement

open Compact Stiff Del MeasureTheory Set

variable {R : ℕ}

/-- The site at the integer offset (m, n) from o. -/
def node (o : Site R R) (m n : ℤ) : Site R R := o + ((m : ZMod R), (n : ZMod R))

theorem node_right (o : Site R R) (m n : ℤ) : node o (m+1) n = node o m n + latticeStep 0 := by
  simp [node, latticeStep, add_assoc]

theorem node_top (o : Site R R) (m n : ℤ) : node o m (n+1) = node o m n + latticeStep 1 := by
  simp [node, latticeStep, add_assoc]

/-- The difference of the sample along one bond. -/
def diff (q : Spins R 3) (a : Fin 2) (p : Site R R) : Amb 3 :=
  (q (p+latticeStep a) : Amb 3) - q p

theorem norm_diff_le_two (q : Spins R 3) (a : Fin 2) (p : Site R R) : ‖diff q a p‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h (x : Site R R) : ‖(q x : Amb 3)‖ = 1 := by simp
  rw [h, h]
  norm_num

/-- The interpolant in one cell, in the cell coordinates. -/
def cell (q : Spins R 3) (p : Site R R) (x y : ℝ) : Amb 3 :=
  (q p : Amb 3) + x • diff q 0 p + y • diff q 1 p +
    max (x+y-1) 0 • (diff q 0 (p+latticeStep 1) - diff q 0 p)

/-- The cell formula in the open cell. -/
theorem affineField_open [NeZero R] (h : ℝ) (o : Site R R) (q : Spins R 3) {m n : ℤ} {z : E2}
    (h0 : z 0/h ∈ Ioo (m:ℝ) (m+1)) (h1 : z 1/h ∈ Ioo (n:ℝ) (n+1)) :
    affineField h o q z = cell q (node o m n) (z 0/h-m) (z 1/h-n) := by
  have f0 : ⌊z 0/h⌋ = m := Int.floor_eq_iff.mpr ⟨h0.1.le, h0.2⟩
  have f1 : ⌊z 1/h⌋ = n := Int.floor_eq_iff.mpr ⟨h1.1.le, h1.2⟩
  have e0 : ((1, 0) : Site R R) = latticeStep 0 := by simp [latticeStep]
  have e1 : ((0, 1) : Site R R) = latticeStep 1 := by simp [latticeStep]
  have e2 : ((1, 1) : Site R R) = latticeStep 0 + latticeStep 1 := by simp [latticeStep]
  simp only [affineField, f0, f1, e0, e1, e2, node, cell, diff, ← add_assoc]
  split_ifs with hl
  · rw [max_eq_right (by linarith), zero_smul]
    module
  · rw [max_eq_left (by linarith [not_le.mp hl]),
      add_right_comm (o + ((m : ZMod R), (n : ZMod R))) (latticeStep 1)]
    module

/-- Off the grid lines and the diagonals of spacing h. -/
def Generic (h : ℝ) (z : E2) : Prop :=
  ∀ k : ℤ, z 0 ≠ h*k ∧ z 1 ≠ h*k ∧ z 0 + z 1 ≠ h*k

private theorem volume_level (f : E2 →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) :
    volume {z : E2 | f z = c} = 0 := by
  obtain ⟨z₀, hz₀⟩ := LinearMap.surjective hf c
  have he : {z : E2 | f z = c} = (fun z => -z₀ + z) ⁻¹' (LinearMap.ker f : Set E2) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add,
      map_neg, hz₀]
    constructor <;> intro <;> linarith
  rw [he, measure_preimage_add]
  exact Measure.addHaar_submodule _ _ (mt LinearMap.ker_eq_top.mp hf)

theorem ae_generic (h : ℝ) : ∀ᵐ z : E2, Generic h z := by
  refine ae_all_iff.mpr fun k => ?_
  have level : ∀ f : E2 →ₗ[ℝ] ℝ, ∀ v : E2, f v ≠ 0 → ∀ᵐ z : E2, f z ≠ h*k := by
    intro f v hv
    have hf : f ≠ 0 := fun h0 => hv (by simp [h0])
    rw [ae_iff]
    simpa using volume_level f hf (h*k)
  let f : Fin 2 → E2 →ₗ[ℝ] ℝ := fun i => EuclideanSpace.projₗ (𝕜 := ℝ) i
  have h0 := level (f 0) (EuclideanSpace.single 0 1)
    (by change (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) 0 ≠ 0; simp)
  have h1 := level (f 1) (EuclideanSpace.single 1 1)
    (by change (EuclideanSpace.single (1 : Fin 2) (1:ℝ)) 1 ≠ 0; simp)
  have h2 := level (f 0 + f 1) (EuclideanSpace.single 0 1) (by
    change (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) 0 +
      (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) 1 ≠ 0
    simp)
  filter_upwards [h0, h1, h2] with z a b c
  exact ⟨a, b, c⟩

end SigmaModel.DelLocalIncrement
