module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.BigOperators.Field

/-! # Finite continuous subpartitions on compact sets, P2:L5424. -/

public section

open Set
open scoped Topology

namespace SigmaModel.EntropyMoments

universe u

/-- A compact set admits finitely many nonnegative continuous weights of small
diameter, with sum one on the compact set and at most one everywhere. -/
theorem small_cells {X : Type u} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∃ (ι : Type u) (_ : Fintype ι) (w : ι → BoundedContinuousFunction X ℝ),
      (∀ i x, 0 ≤ w i x) ∧ (∀ x, ∑ i, w i x ≤ 1) ∧
      (∀ x ∈ K, ∑ i, w i x = 1) ∧
      ∀ i x y, w i x ≠ 0 → w i y ≠ 0 → dist x y ≤ 2 * r := by
  classical
  obtain ⟨s, _, hs, hcover⟩ := hK.finite_cover_balls (show 0 < r / 2 by positivity)
  let ι := s
  let : Fintype ι := hs.fintype
  let u (i : ι) (x : X) := max 0 (r - dist x i.1)
  let S (x : X) := ∑ i, u i x
  let v (i : ι) (x : X) := u i x / max (r / 2) (S x)
  have hd (x : X) : 0 < max (r / 2) (S x) :=
    (show 0 < r / 2 by positivity).trans_le (le_max_left _ _)
  have hu (i : ι) (x : X) : 0 ≤ u i x := le_max_left _ _
  have hv (i : ι) (x : X) : 0 ≤ v i x := div_nonneg (hu i x) (hd x).le
  have hvs (x : X) : ∑ i, v i x ≤ 1 := by
    simp only [v, ← Finset.sum_div, div_le_one (hd x)]
    exact le_max_right _ _
  have hv1 (i : ι) (x : X) : v i x ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hv j x) (Finset.mem_univ i)).trans (hvs x)
  have hvc (i : ι) : Continuous (v i) := by
    dsimp [v, S, u]
    exact (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).div
      (continuous_const.max (continuous_finsetSum _ fun _ _ =>
        continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))))
      (fun x => (hd x).ne')
  let w (i : ι) : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨v i, hvc i⟩ 1 (fun x y => by
      change dist (v i x) (v i y) ≤ 1
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hv i x, hv1 i y], by linarith [hv1 i x, hv i y]⟩)
  refine ⟨ι, inferInstance, w, hv, hvs, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hcover hx)
    have hlt : dist x i < r / 2 := hxi
    have hs' : r / 2 ≤ S x := by
      calc
        r / 2 ≤ u ⟨i, hi⟩ x := (by linarith : r / 2 ≤ r - dist x i) |>.trans
          (le_max_right _ _)
        _ ≤ S x := Finset.single_le_sum (fun j _ => hu j x) (Finset.mem_univ _)
    change ∑ i, v i x = 1
    simp only [v, ← Finset.sum_div, max_eq_right hs']
    exact div_self ((show 0 < r / 2 by positivity).trans_le hs').ne'
  · intro i x y hx hy
    have hdist (z : X) (hz : w i z ≠ 0) : dist z i.1 ≤ r := by
      by_contra! hn
      apply hz
      change u i z / _ = 0
      rw [show u i z = 0 from max_eq_left (by change r - dist z i.1 ≤ 0; linarith), zero_div]
    calc
      dist x y ≤ dist x i.1 + dist i.1 y := dist_triangle _ _ _
      _ ≤ 2 * r := by linarith [hdist x hx, hdist y hy, dist_comm i.1 y]

end SigmaModel.EntropyMoments

