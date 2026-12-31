module

public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Statements.Grad.LiftParts
public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity
public import SigmaModel.Proofs.Stiff.Inverse.Weights
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# GradSourceBound, spatial sums
P2:L3146–3167. Exponential weights on the block metric are summable on either grid.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad Finset

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}

theorem edge_antitone {R : ℕ} [NeZero R] {F : Type*} [NormedAddCommGroup F]
    {α η : ℝ} (h : α ≤ η) (v : Site R R → F) (X : Site R R) :
    edgeAverage η v X ≤ edgeAverage α v X := by
  unfold edgeAverage
  refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)

theorem scale_shift (hb : 0 ≤ D.b) {α : ℝ} (hα : 0 ≤ α) (x y : g.X) :
    localScale D α V y ≤ Real.exp (α * siteDist (g.index x) (g.index y)) * localScale D α V x := by
  unfold localScale
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (Real.rpow_nonneg hb _)
    (Real.one_le_exp (by positivity))) (GradCoordinateMoments.edgeAverage_shift hα _ _ _)

theorem mass_fine {L : ℕ} (hg : g.Legal) (hgL : g.L = L) {η H : ℝ}
    (hH : ∀ (R : ℕ) [NeZero R] (x : Site R R), ∑ y, Real.exp (-η * siteDist x y) ≤ H)
    (x : g.X) :
    ∑ y : g.X, Real.exp (-η * siteDist (g.index x) (g.index y)) ≤ (L+1 : ℝ)^2 * H := by
  classical
  have he : ∑ y : g.X, Real.exp (-η * siteDist (g.index x) (g.index y)) =
      ∑ Y : g.Y, ∑ y ∈ (univ : Finset g.X).filter (fun y => g.index y = Y),
        Real.exp (-η * siteDist (g.index x) (g.index y)) :=
    (sum_fiberwise univ g.index _).symm
  rw [he]
  have hcard (Y : g.Y) :
      ((univ : Finset g.X).filter (fun y => g.index y = Y)).card ≤ (L+1)^2 := by
    rw [← hgL]
    exact CompactMinimumTools.block_card_le g (CompactMinimumComparison.partition_index g hg) Y
  calc
    _ ≤ ∑ Y : g.Y, (L+1 : ℝ)^2 * Real.exp (-η * siteDist (g.index x) Y) := by
      refine sum_le_sum fun Y _ => ?_
      have hh : ∑ y ∈ (univ : Finset g.X).filter (fun y => g.index y = Y),
          Real.exp (-η * siteDist (g.index x) (g.index y)) =
          ∑ _y ∈ (univ : Finset g.X).filter (fun y => g.index y = Y),
            Real.exp (-η * siteDist (g.index x) Y) :=
        sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
      rw [hh, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard Y) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hH g.coarse (g.index x)) (sq_nonneg _)

theorem precision_offdiag (hleg : g.Legal) {a B γ : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hprec : D.Precision γ B a) {x y : g.X} (hxy : x ≠ y) :
    |g.A D.φ D.incoming.K x y| ≤ B * Real.exp (2*a) *
      Real.exp (-a * siteDist (g.index x) (g.index y)) := by
  obtain ⟨_, _, hrow, _, _, _⟩ := hprec
  have hn : (1 : ℝ) ≤ siteDist x y := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h0 =>
      hxy ((Bg.PathGeometry.dist_zero_iff x y).mp h0)
  have ht : |g.A D.φ D.incoming.K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B :=
    (single_le_sum (f := fun y => |g.A D.φ D.incoming.K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L)) (fun _ _ => by positivity) (mem_univ y)).trans (hrow x)
  have h1 : |g.A D.φ D.incoming.K x y| * Real.exp (a * siteDist x y / g.L) ≤ B := by
    refine le_trans ?_ ht
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _)
      (one_le_pow₀ hn)) (Real.exp_nonneg _)
  have h2 := (le_div_iff₀ (Real.exp_pos (a * siteDist x y / g.L))).mpr h1
  rw [div_eq_mul_inv, ← Real.exp_neg] at h2
  refine h2.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  have hh := GradCoordinateMoments.index_dist_le g hleg x y
  have hh' := mul_le_mul_of_nonneg_left hh ha
  rw [mul_add, ← mul_div_assoc] at hh'
  linarith only [hh']

end SigmaModel.GradSourceBound

