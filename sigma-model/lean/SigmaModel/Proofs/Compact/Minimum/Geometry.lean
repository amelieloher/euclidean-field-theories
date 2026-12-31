module

public import SigmaModel.Statements.Compact.Kernels
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Coarse label distances for CompactMinimum (P2:L1049–1053)

The block map is nonexpanding for graph distance. Exponential sums are uniform
in the period, also for labels pulled back along the block map.
-/

public section

namespace SigmaModel.CompactMinimumTools

open Compact Bg PathGeometry

noncomputable section

/-- The square torus graph distance as a local pseudometric instance. -/
@[expose, instance_reducible] def siteMetric (R : ℕ) : PseudoMetricSpace (Site R R) where
  dist x y := siteDist x y
  dist_self x := by simp [siteDist]
  dist_comm x y := by exact_mod_cast PathGeometry.dist_comm x y
  dist_triangle x y z := by exact_mod_cast PathGeometry.dist_triangle x y z

theorem index_dist_le (g : Grid)
    (hstep : ∀ x μ, siteDist (g.index x) (g.index (x + step g.fine g.fine μ)) ≤ 1)
    (x y : g.X) : siteDist (g.index x) (g.index y) ≤ siteDist x y := by
  let l := (coordinatePath (centeredSite (y - x))).length
  have hpath (j : Fin l) :
      siteDist (g.index (pathVertex x y j)) (g.index (pathVertex x y (j + 1))) ≤ 1 := by
    have h := bond_vertices x y j
    split at h <;> obtain ⟨h₁, h₂⟩ := h
    · rw [← h₁, ← h₂]
      exact hstep _ _
    · rw [← h₁, ← h₂, PathGeometry.dist_comm]
      exact hstep _ _
  have h (j : ℕ) (hj : j ≤ l) :
      siteDist (g.index x) (g.index (pathVertex x y j)) ≤ j := by
    induction j with
    | zero => rw [vertex_zero]; simp [siteDist]
    | succ j ih =>
      exact (PathGeometry.dist_triangle _ _ _).trans
        (Nat.add_le_add (ih (by omega)) (hpath ⟨j, by omega⟩))
  have hlast := h l le_rfl
  rw [show pathVertex x y l = y from vertex_end x y] at hlast
  exact hlast.trans_eq (path_length x y)

theorem site_exp_mass {a : ℝ} (ha : 0 < a) (R : ℕ) [NeZero R] (x : Site R R) :
    ∑ y, Real.exp (-a * siteDist x y) ≤ DriftHighPrediction.latticeExpSum a := by
  have hdist (y : Site R R) : (Periods.square R R).dist x y ≤ siteDist x y := by
    obtain ⟨z, hz, h⟩ := ObsLoads.graphDist_witness (Periods.square R R) x y
    rw [← SquareTorus.graphDist_eq, ← h]
    exact (ObsTorus.dist_le _ hz).trans (ObsLoads.euclNorm_le_stepNorm z)
  apply (Finset.sum_le_sum (fun y _ => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hdist y) (neg_nonpos.mpr ha.le)))).trans
  simpa only [tsum_fintype] using (DriftHighPrediction.dist_exp_mass
    (Periods.square R R) ha x).2

theorem block_card_le (g : Grid)
    (h : ∀ x : g.X, ∀ j : Fin 2,
      let a := if j = 0 then x.1.val else x.2.val
      let Y := if j = 0 then (g.index x).1.val else (g.index x).2.val
      axisStart g.L g.remainder Y ≤ a ∧ a < axisStart g.L g.remainder (Y + 1))
    (Y : g.Y) : (g.block Y).card ≤ (g.L + 1) ^ 2 := by
  classical
  let f (x : g.X) :=
    (x.1.val - axisStart g.L g.remainder Y.1.val,
      x.2.val - axisStart g.L g.remainder Y.2.val)
  have hbounds {x : g.X} (hx : x ∈ g.block Y) :
      axisStart g.L g.remainder Y.1.val ≤ x.1.val ∧
      axisStart g.L g.remainder Y.2.val ≤ x.2.val ∧
      (f x).1 < g.L + 1 ∧ (f x).2 < g.L + 1 := by
    have he : g.index x = Y := (Finset.mem_filter.mp hx).2
    have h₁ := h x 0
    have h₂ := h x 1
    simp [he] at h₁ h₂
    simp only [f]
    have hup (y : ℕ) : axisStart g.L g.remainder (y + 1) ≤
        axisStart g.L g.remainder y + (g.L + 1) := by
      unfold axisStart
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h₃ := hup Y.1.val
    have h₄ := hup Y.2.val
    omega
  have hc := Finset.card_le_card_of_injOn f
    (s := g.block Y) (t := (Finset.range (g.L + 1)) ×ˢ (Finset.range (g.L + 1)))
    (by
      intro x hx
      obtain ⟨_, _, h₁, h₂⟩ := hbounds hx
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h₁, Finset.mem_range.mpr h₂⟩)
    (by
      intro x hx y hy he
      obtain ⟨hx₁, hx₂, _, _⟩ := hbounds hx
      obtain ⟨hy₁, hy₂, _, _⟩ := hbounds hy
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change x.1.val - _ = y.1.val - _ at h₁
      change x.2.val - _ = y.2.val - _ at h₂
      exact Prod.ext (ZMod.val_injective _ (by omega)) (ZMod.val_injective _ (by omega)))
  simpa [pow_two] using hc

theorem fine_exp_mass (g : Grid) (B : ℕ) (hB : ∀ Y, (g.block Y).card ≤ B)
    {a : ℝ} (ha : 0 < a) (Y : g.Y) :
    ∑ x, Real.exp (-a * siteDist (g.index x) Y) ≤ B * DriftHighPrediction.latticeExpSum a := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ g.index]
  calc
    _ = ∑ Z : g.Y, (g.block Z).card * Real.exp (-a * siteDist Z Y) := by
      apply Finset.sum_congr rfl
      intro Z _
      change ∑ x ∈ g.block Z, _ = _
      rw [Finset.sum_congr rfl (fun x hx =>
        show Real.exp (-a * siteDist (g.index x) Y) =
          Real.exp (-a * siteDist Z Y) by rw [(Finset.mem_filter.mp hx).2])]
      simp
    _ ≤ ∑ Z : g.Y, B * Real.exp (-a * siteDist Z Y) :=
      Finset.sum_le_sum fun Z _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB Z) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [PathGeometry.dist_comm _ Y]
      exact site_exp_mass ha _ Y

end

end SigmaModel.CompactMinimumTools
