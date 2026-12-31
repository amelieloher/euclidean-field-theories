module

public import Phi44.Proofs.S1011.Block.ReferenceLimit
public import Phi44.Defs.P1.Block
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Levels.Geometry
import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # The finite block and its centered representatives

This identifies the block in line 3594 on the torus with the block of
lattice sites and gives a summable envelope for the fourth powers.
-/

noncomputable section

open Set Filter Matrix MeasureTheory
open scoped Matrix Topology

namespace Phi44.Proofs.BlockCells

private theorem centeredBlock_coords (s : ℕ) (x : Site) :
    x ∈ centredBlock s ↔ ∀ i, 2 * |x i| < (s : ℤ) := by
  simp only [centredBlock, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  constructor
  · exact And.right
  · intro hi
    have hh := abs_le.mp (show |x i| ≤ (s : ℤ) by linarith only [hi, abs_nonneg (x i)])
    exact ⟨hh, hi⟩

private theorem lift_reduce_of_mem_block {s N : ℕ} [NeZero s] [NeZero N] {x : Site}
    (hx : x ∈ centredBlock s) : blockLift (blockReduce (s * N) x) = x := by
  ext i
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨rfl, ?_⟩
  have hh := (centeredBlock_coords s x).mp hx i
  have hp : (s : ℤ) ≤ (s * N : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right s (NeZero.pos _)
  have he : |x i| * 2 < (s * N : ℕ) := by linarith only [hh, hp]
  exact ⟨by linarith only [he, neg_abs_le (x i)], by linarith only [he, le_abs_self (x i)]⟩

private theorem mem_torus_block_iff {s N : ℕ} [NeZero s] [NeZero N] (x : TorusSite (s * N)) :
    inBlock s (0 : TorusSite N) x ↔ blockLift x ∈ centredBlock s := by
  unfold inBlock torusDistInf
  have hzero : scaleSite s (0 : TorusSite N) = 0 := by
    ext i
    simp [scaleSite]
  rw [hzero, centeredBlock_coords]
  calc
    _ ↔ ∀ i : Fin 4, ((cdist (x i) 0 : ℕ) : ℝ) < (s : ℝ) / 2 := by
      constructor
      · intro h i
        refine lt_of_le_of_lt ?_ h
        exact_mod_cast Finset.le_sup (f := fun i => cdist (x i) 0) (Finset.mem_univ i)
      · intro h
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup
          (s := (Finset.univ : Finset (Fin 4))) Finset.univ_nonempty (fun i => cdist (x i) 0)
        change ((Finset.univ.sup fun k => cdist (x k) 0 : ℕ) : ℝ) < _
        rw [hi]
        exact h i
    _ ↔ _ := by
      refine forall_congr' fun i => ?_
      rw [cdist_eq_valMinAbs, sub_zero, ← Int.cast_natCast, ← Int.abs_eq_natAbs,
        lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
      unfold blockLift
      exact_mod_cast Iff.rfl

private theorem torus_block_image {s N : ℕ} [NeZero s] [NeZero N] :
    Finset.univ.filter (inBlock s (0 : TorusSite N)) =
      (centredBlock s).image (blockReduce (s * N)) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [mem_torus_block_iff]
  constructor
  · intro hx
    exact ⟨blockLift x, hx, blockReduce_lift x⟩
  · rintro ⟨z, hz, rfl⟩
    rwa [lift_reduce_of_mem_block hz]

/-- At the origin, the torus block average uses exactly the lattice block. -/
public theorem blockRow_zero_sum {s N : ℕ} [NeZero s] [NeZero N] (φ : TorusField (s * N)) :
    (blockAvg s N *ᵥ φ) 0 = (s : ℝ)⁻¹ ^ 3 * ∑ z ∈ centredBlock s, φ (blockReduce (s * N) z) := by
  classical
  have hcoe : ((s : ℝ) ^ 3)⁻¹ = (s : ℝ)⁻¹ ^ 3 := (inv_pow _ _).symm
  simp only [mulVec, dotProduct, blockAvg, Matrix.of_apply, ite_mul, zero_mul, hcoe]
  rw [← Finset.sum_filter, torus_block_image, Finset.sum_image, Finset.mul_sum]
  intro x hx y hy he
  rw [← lift_reduce_of_mem_block (N := N) hx, ← lift_reduce_of_mem_block (N := N) hy, he]

/-- A representative of a site in the block has Euclidean norm at most its side. -/
public theorem blockSiteNorm_le {s : ℕ} {x : Site} (hx : x ∈ centredBlock s) :
    siteNorm x ≤ s := by
  have hcoord (i : Fin 4) : |(x i : ℝ)| ≤ (s : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hh : (2 : ℝ) * |(x i : ℝ)| < (s : ℝ) := by exact_mod_cast (centeredBlock_coords s x).mp hx i
    linarith only [hh]
  rw [siteNorm]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Nat.cast_nonneg _, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 4, ((s : ℝ) / 2) ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = _ := by norm_num; ring

/-- The factor needed to compare a column's decay with the distance to the block center. -/
public theorem blockLift_dist_le {s N : ℕ} [NeZero s] [NeZero N]
    (x : TorusSite (s * N)) {z : Site} (hz : z ∈ centredBlock s) :
    1 + siteNorm (blockLift x) ≤ (2 + 2 * (s : ℝ)) * (1 + torusDist x (blockReduce (s * N) z)) := by
  let y := blockReduce (s * N) z
  have h1 : siteNorm (blockLift x) ≤ torusDist1 x 0 := by
    simpa only [blockDist_lift, sub_zero] using levels_dist_le_dist1 x 0
  have h₂ : torusDist y 0 ≤ s := by
    rw [blockDist_lift, sub_zero, show blockLift y = z from lift_reduce_of_mem_block hz]
    exact blockSiteNorm_le hz
  have htri := levels_dist1_triangle x y 0
  have htri' : (torusDist1 x 0 : ℝ) ≤ torusDist1 x y + torusDist1 y 0 := by exact_mod_cast htri
  have hdist : 0 ≤ torusDist x y := Real.sqrt_nonneg _
  have hcross : 0 ≤ (2 * (s : ℝ)) * torusDist x y := by positivity
  nlinarith only [h1, h₂, htri', levels_dist1_le_two_dist x y, levels_dist1_le_two_dist y 0, hcross]

/-- The power-eight majorant for the centered column is summable on the lattice. -/
public theorem block_summable_decay : Summable (fun x : Site => ((1 + siteNorm x) ^ 8)⁻¹) := by
  let F (x : Site) := ((1 + siteNorm x) ^ 8)⁻¹
  have hI := integrable_one_add_norm (μ := (volume : Measure (Fin 4 → ℝ))) (r := 8)
    (by norm_num)
  refine (hasSum_blockCellSite (r := 1) (F := F) zero_lt_one ?_).summable.congr
    (by intro i; simp [F])
  have hm : Measurable F := measurable_of_countable _
  refine (hI.const_mul (2 ^ 8 : ℝ)).mono'
    (hm.comp (measurable_blockCellSite 1)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun u => ?_
  let x := blockCellSite 1 u
  let v : Fin 4 → ℝ := fun i => x i
  have hv : ‖v‖ ≤ siteNorm x := by
    rw [pi_norm_le_iff_of_nonneg (show 0 ≤ siteNorm x from Real.sqrt_nonneg _)]
    exact fun i => covariance_coordinate_le_norm v i
  have hdist : ‖u - v‖ ≤ 1 / 2 := by
    simpa only [div_one, mul_one] using blockCell_center_dist zero_lt_one u
  have ht := norm_add_le (u - v) v
  rw [sub_add_cancel] at ht
  have hnorm : 1 + ‖u‖ ≤ 2 * (1 + siteNorm x) := by
    linarith only [ht, hv, hdist, show 0 ≤ siteNorm x from Real.sqrt_nonneg _]
  change ‖F x‖ ≤ _
  dsimp only [F]
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖u‖) hnorm 8
  calc
    _ = (2 ^ 8 : ℝ) * ((2 * (1 + siteNorm x)) ^ 8)⁻¹ := by
      rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by positivity)

end Phi44.Proofs.BlockCells
