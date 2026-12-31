module

public import Phi44.Proofs.S7.Capacity.GridPhase
public import Phi44.Proofs.S7.Capacity.Weighted
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block geometry for the localized energy estimates

Paper lines 1067–1076 and 1103. Each fine point has a unique block and
can be expressed relative to that block center using short coordinates.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- The nonoverlapping blocks of odd side partition the fine torus. -/
public theorem capacity_block_existsUnique_of (hT : GaussianReference.planeWave.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) (x : TorusSite (b * N)) :
    ∃! y : TorusSite N, inBlock b y x := by
  classical
  let T := blockAvg b N
  let r := ((b : ℝ) ^ 3)⁻¹
  have hr : 0 < r := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _)
  have hnon (z : TorusSite N) (u : TorusSite (b * N)) : 0 ≤ T z u := by
    change 0 ≤ if inBlock b z u then r else 0
    exact ite_nonneg hr.le le_rfl
  have hcov : ∃ y : TorusSite N, inBlock b y x := by
    by_contra! h
    have hz (y : TorusSite N) : T y x = 0 := ite_eq_right (h y)
    have hG := blockAvg_gram_row_sum hT b N hb x
    have hG0 : ∑ u, (Tᵀ * T) x u = 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hz, zero_mul, sum_const_zero]
    rw [hG0] at hG
    exact (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) 2)).ne' hG.symm
  obtain ⟨y, hy⟩ := hcov
  refine ⟨y, hy, ?_⟩
  intro z hz
  by_contra hzy
  have hTT := blockAvgMulTranspose b hb N
  have hsum : ∑ u, T z u * T y u = 0 := by
    simpa only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hzy, smul_zero] using
      congrArg (fun M : Matrix (TorusSite N) (TorusSite N) ℝ => M z y) hTT
  have hxz : T z x = r := ite_eq_left hz
  have hxy : T y x = r := ite_eq_left hy
  have hh := single_le_sum (f := fun u => T z u * T y u)
    (fun u _ => mul_nonneg (hnon z u) (hnon y u)) (mem_univ x)
  rw [hxy, hxz, hsum] at hh
  exact (mul_pos hr hr).not_ge hh

/-- Block containing a fine point. -/
public noncomputable def capacityBlockIndex {b N : ℕ} [NeZero b] [NeZero N]
    (hT : GaussianReference.planeWave.Stmt) (hb : Odd b) (x : TorusSite (b * N)) : TorusSite N :=
  Classical.choose (capacity_block_existsUnique_of hT hb x)

public theorem capacityBlockIndex_mem {b N : ℕ} [NeZero b] [NeZero N]
    (hT : GaussianReference.planeWave.Stmt) (hb : Odd b) (x : TorusSite (b * N)) :
    inBlock b (capacityBlockIndex hT hb x) x :=
  (Classical.choose_spec (capacity_block_existsUnique_of hT hb x)).1

public theorem capacityBlockIndex_eq {b N : ℕ} [NeZero b] [NeZero N]
    (hT : GaussianReference.planeWave.Stmt) (hb : Odd b) {x : TorusSite (b * N)} {y : TorusSite N}
    (hy : inBlock b y x) : capacityBlockIndex hT hb x = y :=
  ((Classical.choose_spec (capacity_block_existsUnique_of hT hb x)).2 y hy).symm

/-- The shortest coordinate displacement on a lattice torus. -/
@[expose] public def capacityDisplacement {N : ℕ} [NeZero N] (x y : TorusSite N) : Site :=
  fun i => (y i - x i).valMinAbs

public theorem capacity_displacement_add {N : ℕ} [NeZero N] (x y : TorusSite N) :
    x + (fun i => (capacityDisplacement x y i : ZMod N)) = y := by
  funext i
  simp only [Pi.add_apply, capacityDisplacement, ZMod.coe_valMinAbs, add_sub_cancel]

public theorem capacity_displacement_size {N : ℕ} [NeZero N] (x y : TorusSite N) :
    capacityOffsetSize (capacityDisplacement x y) = (torusDist1 y x : ℝ) := by
  unfold capacityDisplacement capacityOffsetSize
  rw [torusDist1_eq_l1_minLift]
  rfl

/-- Every point can be represented as an integer displacement from
the lifted block center. -/
public theorem capacity_offset_displacement {b N : ℕ} [NeZero b] [NeZero N]
    (y : TorusSite N) (x : TorusSite (b * N)) :
    capacityOffsetSite b y (capacityDisplacement (scaleSite b y) x) = x :=
  capacity_displacement_add _ _

/-- Adding a displacement before or after evaluating the offset gives
the same fine site. -/
public theorem capacity_offset_add {b N : ℕ} [NeZero b] [NeZero N] (x : TorusSite N) (u v : Site) :
    capacityOffsetSite b x (u + v) =
      capacityOffsetSite b x u + (fun i => (v i : ZMod (b * N))) := by
  funext i
  simp only [capacityOffsetSite, Pi.add_apply, Int.cast_add, add_assoc]

/-- Summing by block is a partition of the fine-site sum. -/
public theorem capacity_sum_by_block_of (hT : GaussianReference.planeWave.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) (f : TorusSite (b * N) → ℝ) :
    ∑ y : TorusSite N, ∑ x ∈ univ.filter (inBlock b y), f x = ∑ x, f x := by
  classical
  rw [show (∑ y : TorusSite N, ∑ x ∈ univ.filter (inBlock b y), f x) =
    ∑ y : TorusSite N, ∑ x : TorusSite (b * N), if inBlock b y x then f x else 0 by
      simp only [sum_filter], sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let y := capacityBlockIndex hT hb x
  rw [sum_eq_single y]
  · exact ite_eq_left (capacityBlockIndex_mem hT hb x)
  · intro z _ hzy
    exact ite_eq_right fun hz => hzy (capacityBlockIndex_eq hT hb hz).symm
  · simp only [mem_univ, not_true_eq_false, false_implies]

end Phi44.Proofs
