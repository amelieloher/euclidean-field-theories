module

public import SigmaModel.Proofs.Compact.Quartic.Geometry
public import SigmaModel.Statements.Pred.Incoming
public import SigmaModel.Defs.Grad.Metric
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import SigmaModel.Proofs.Pred.Distance.GridDistance

/-!
# Lattice estimates for `GradTaylorJetsZero`

P2:L3112–3121. The chords of a field are bounded along coordinate paths by its edge
variations, and the block distance is bounded by the fine distance.
-/

public section

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Bg.PathGeometry

/-- A chord is bounded by the edge variations along a coordinate path, weighted from its
initial site. -/
theorem norm_sub_le_path {R : ℕ} [NeZero R] {F : Type*} [NormedAddCommGroup F]
    (V : Site R R → F) {κ : ℝ} (hκ : 0 ≤ κ) (x y : Site R R) :
    ‖V y - V x‖ ≤ Real.exp (κ * siteDist x y) *
      ∑ z, Real.exp (-κ * siteDist x z) * edgeVariation V z := by
  classical
  have hρ (z : Site R R) : 0 ≤ edgeVariation V z := Real.sqrt_nonneg _
  have hlen := path_length x y
  have hstep (j : Fin (Bg.coordinatePath (Bg.centeredSite (y - x))).length) :
      ‖Bg.pathIncrement V x y j‖ ≤ Real.exp (κ * siteDist x y) *
        (Real.exp (-κ * siteDist x (pathVertex x y j)) *
          edgeVariation V (pathVertex x y j)) := by
    have h0 := dist_vertex x y (j := j) (Nat.le_of_lt j.isLt)
    have h1 := dist_vertex x y (j := j + 1) (Nat.succ_le_of_lt j.isLt)
    have htri := dist_triangle x (pathVertex x y j) (pathVertex x y (j + 1))
    have hle : siteDist (pathVertex x y j) (pathVertex x y (j + 1)) ≤ 1 := by
      have hb := bond_vertices x y j
      dsimp only at hb
      split at hb
      · have h := dist_step_le (Bg.pathBond x y j)
        rwa [hb.2, hb.1] at h
      · have h := dist_step_le (Bg.pathBond x y j)
        rw [hb.2, hb.1, dist_comm] at h
        exact h
    have hone : siteDist (pathVertex x y j) (pathVertex x y (j + 1)) = 1 := by omega
    have hinc : ‖Bg.pathIncrement V x y j‖ ≤ edgeVariation V (pathVertex x y j) := by
      rw [increment_eq_sub]
      refine Real.le_sqrt_of_sq_le ?_
      have h := Finset.single_le_sum (s := Finset.univ) (a := pathVertex x y (j + 1))
        (f := fun z => if siteDist (pathVertex x y j) z = 1
          then ‖V z - V (pathVertex x y j)‖ ^ 2 else 0)
        (fun z _ => by split <;> positivity) (Finset.mem_univ _)
      simpa only [hone, ite_true] using h
    refine hinc.trans ?_
    rw [← mul_assoc, ← Real.exp_add, h0]
    refine le_mul_of_one_le_left (hρ _) (Real.one_le_exp ?_)
    have hj : (j : ℕ) ≤ siteDist x y := (Nat.le_of_lt j.isLt).trans_eq hlen
    have h : ((j : ℕ) : ℝ) ≤ siteDist x y := by exact_mod_cast hj
    nlinarith
  have hinj : Function.Injective
      (fun j : Fin (Bg.coordinatePath (Bg.centeredSite (y - x))).length =>
        pathVertex x y j) := by
    intro i j h
    have := vertex_injective x y (a₁ := i.castSucc) (a₂ := j.castSucc) h
    exact Fin.castSucc_injective _ this
  rw [← sum_pathIncrement V x y]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hstep j).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  rw [← Finset.sum_image (f := fun z => Real.exp (-κ * siteDist x z) * edgeVariation V z)
    hinj.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun z _ _ => mul_nonneg (Real.exp_nonneg _) (hρ z)

/-- The edge variations of a field in a chart are bounded by the chart radius. -/
theorem edgeVariation_le_chart : ∃ N : ℝ, 0 < N ∧ ∀ (R : ℕ) [NeZero R] (n : ℕ) (τ : ℝ),
    0 ≤ τ → ∀ q ∈ chart (n := n) (R := R) τ, ∀ z,
      edgeVariation (Bg.ambientConfig q) z ≤ N * τ := by
  obtain ⟨M, hM, hmass⟩ := CompactQuartic.exp_mass (show (0 : ℝ) < 1 by norm_num)
  refine ⟨Real.exp 1 * M, by positivity, ?_⟩
  intro R _ n τ hτ q hq z
  have h1 : edgeVariation (Bg.ambientConfig q) z ≤
      ∑ y, (Real.exp 1 * τ) * Real.exp (-1 * siteDist z y) := by
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
    refine le_trans (Finset.sum_le_sum fun y _ => ?_)
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun y => (Real.exp 1 * τ) * Real.exp (-1 * siteDist z y))
        fun _ _ => by positivity)
    split
    · rename_i h
      have hc := CompactQuartic.chord_distance q (u := τ) (fun e => (hq e).le) z y
      rw [h, Nat.cast_one, one_mul] at hc
      have he : Real.exp 1 * τ * Real.exp (-1 * siteDist z y) = τ := by
        rw [h, Nat.cast_one, mul_one, mul_right_comm, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul]
      rw [he]
      exact pow_le_pow_left₀ (norm_nonneg _) hc 2
    · exact sq_nonneg _
  refine h1.trans ?_
  rw [← Finset.mul_sum, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hmass R z) (Real.exp_nonneg _)) hτ

/-- Blocks are not farther apart than their sites, up to two. -/
theorem block_dist_le (g : Grid) (hg : g.Legal) (x y : g.X) :
    (siteDist (g.index x) (g.index y) : ℝ) ≤ siteDist x y + 2 := by
  have h := (CutGridDistance.proof.1 g hg).1 x y
  have hL : (1 : ℝ) ≤ g.L := by exact_mod_cast (le_trans (by norm_num) hg.2.1 : 1 ≤ g.L)
  by_contra hc
  have h2 : 0 ≤ (siteDist (g.index x) (g.index y) : ℝ) - 2 := by
    have : (0 : ℝ) ≤ siteDist x y := Nat.cast_nonneg _
    linarith
  have h3 := le_mul_of_one_le_left h2 hL
  linarith

end SigmaModel.GradTaylorJetsZero
