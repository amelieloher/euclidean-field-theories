module

public import SigmaModel.Statements.Gap.Density
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import SigmaModel.Proofs.Gap.DirectInfluence.TorusStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `GapBoundarySum` (`u.gap.direct`, `e.gap.direct`)

P2:L5782–5783: the exponential pair sum is charged to the inner boundary of the first set.
A shortest path from `x ∈ S` to `y ∉ S` leaves `S` through a vertex `b` of the boundary with
`dist(x, b) + dist(b, y) ≤ dist(x, y)`. Both sums from `b` are then bounded uniformly in the
period, and half of the exponent is reserved for the separation.
-/

public section

namespace SigmaModel.GapBoundarySum

open SigmaModel.Gap

/-- A shortest path leaving `S` passes through the boundary of `S`. -/
theorem exists_boundary_between {w : ℕ} [NeZero w] (hw : 2 ≤ w) (S : Finset (Site w w))
    (x y : Site w w) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ b ∈ boundary S, siteDist x b + siteDist b y ≤ siteDist x y := by
  induction hn : siteDist x y using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    obtain ⟨x', h1, h2⟩ := exists_neighbour_closer hw hw x y hxy
    by_cases hx' : x' ∈ S
    · obtain ⟨b, hb, h3⟩ := ih (siteDist x' y) (by omega) x' hx' rfl
      refine ⟨b, hb, ?_⟩
      have h4 := CompactLocalCentres.siteDist_triangle x x' b
      omega
    · refine ⟨x, ?_, ?_⟩
      · simp only [boundary, Finset.mem_filter]
        exact ⟨hx, x', hx', h1⟩
      · have : siteDist x x = 0 := by simp [siteDist]
        omega

/-- The pair sum is at most the sum over the boundary of the product of the two sums. -/
theorem pair_sum_le {w : ℕ} [NeZero w] (hw : 2 ≤ w) (S T : Finset (Site w w))
    (hST : Disjoint S T) (c : ℝ) (hc : 0 ≤ c) :
    ∑ x ∈ S, ∑ y ∈ T, Real.exp (-c * siteDist x y) ≤
      ∑ b ∈ boundary S,
        (∑ x ∈ S, Real.exp (-c * siteDist x b)) *
          ∑ y ∈ T, Real.exp (-c * siteDist b y) := by
  have h : ∀ x ∈ S, ∀ y ∈ T, Real.exp (-c * siteDist x y) ≤
      ∑ b ∈ boundary S, Real.exp (-c * siteDist x b) * Real.exp (-c * siteDist b y) := by
    intro x hx y hy
    obtain ⟨b, hb, hd⟩ :=
      exists_boundary_between hw S x y hx (Finset.disjoint_right.1 hST hy)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun b => Real.exp (-c * siteDist x b) * Real.exp (-c * siteDist b y))
      (fun _ _ => by positivity) hb)
    rw [← Real.exp_add, Real.exp_le_exp]
    have hd' : (siteDist x b : ℝ) + siteDist b y ≤ siteDist x y := by exact_mod_cast hd
    have := mul_le_mul_of_nonneg_left hd' hc
    linarith
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h x hx y hy).trans_eq ?_
  simp only [Finset.sum_mul_sum]
  exact (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm

end SigmaModel.GapBoundarySum

namespace SigmaModel

open Gap GapBoundarySum

/-- `e.gap.direct`, P2:L5782–5783. -/
theorem GapBoundarySum.proof : GapBoundarySum.Stmt := by
  intro C c hC hc
  obtain ⟨B, hB, hsum⟩ := CompactLocalCentres.exp_siteDist_sum hc
  obtain ⟨B', hB', hsum'⟩ := CompactLocalCentres.exp_siteDist_sum (half_pos hc)
  refine ⟨C * (B * B'), c / 2, by positivity, half_pos hc, ?_⟩
  intro w hw _ S T hST t ht
  have hrow : ∀ b ∈ boundary S,
      (∑ x ∈ S, Real.exp (-c * siteDist x b)) * ∑ y ∈ T, Real.exp (-c * siteDist b y) ≤
        B * B' * Real.exp (-(c / 2) * t) := by
    intro b hb
    have hbS : b ∈ S := by
      simp only [boundary, Finset.mem_filter] at hb
      exact hb.1
    have h1 : ∑ x ∈ S, Real.exp (-c * siteDist x b) ≤ B := by
      refine le_trans ?_ (hsum w b)
      simp only [fun x : Site w w => SquareTorus.siteDist_comm x b]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have h2 : ∑ y ∈ T, Real.exp (-c * siteDist b y) ≤ B' * Real.exp (-(c / 2) * t) := by
      have hterm : ∀ y ∈ T, Real.exp (-c * siteDist b y) ≤
          Real.exp (-(c / 2) * siteDist b y) * Real.exp (-(c / 2) * t) := by
        intro y hy
        rw [← Real.exp_add, Real.exp_le_exp]
        have hd : (t : ℝ) ≤ siteDist b y := by exact_mod_cast ht b hbS y hy
        have := mul_le_mul_of_nonneg_left hd (half_pos hc).le
        linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hsum' w b)) (Real.exp_pos _).le
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    calc _ ≤ B * (B' * Real.exp (-(c / 2) * t)) :=
          mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by linarith)
      _ = _ := by ring
  have h := (pair_sum_le (by omega) S T hST c hc.le).trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  unfold interaction
  refine (mul_le_mul_of_nonneg_left h hC.le).trans_eq ?_
  ring

end SigmaModel
