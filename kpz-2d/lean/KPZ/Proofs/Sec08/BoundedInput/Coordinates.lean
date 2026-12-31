module

public import KPZ.Proofs.Sec08.BoundedInput.Lattice
public import KPZ.Defs.Plane
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

/-! Coordinate bounds for the lattice interpolation in Lemma 8.11
(Step 2 of the proof). -/

open Set
open scoped BigOperators

namespace KPZ.BoundedInputProof

/-- A semiconvex function is bounded at a point by its values at adjacent lattice points.
Each coordinate of a tested lattice point is at most two units from the corresponding
coordinate of the interpolation point. -/
public theorem abs_le_of_semiconvex_lattice {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hc : ConvexOn ℝ univ fun z => f z + (∑ j, z j ^ 2) / 2)
    (x : ι → ℝ) {M : ℝ}
    (hM : ∀ k : ι → ℤ, (∀ j, |(k j : ℝ) - x j| ≤ 2) → |f (fun j => k j)| ≤ M) :
    |f x| ≤ 3 * M + Fintype.card ι := by
  let i (j : ι) := (⌊x j⌋ : ℝ)
  let q (z : ι → ℝ) := (∑ j, (z j - i j) ^ 2) / 2
  have he (z : ι → ℝ) : f z + q z =
      (f z + (∑ j, z j ^ 2) / 2) + (∑ j, -((i j) * z j)) + (∑ j, i j ^ 2) / 2 := by
    dsimp only [q]
    have hs : (∑ j, (z j - i j) ^ 2) =
        (∑ j, z j ^ 2) + 2 * (∑ j, -(i j * z j)) + ∑ j, i j ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs]
    ring
  have hlin : ConvexOn ℝ univ (fun z : ι → ℝ => ∑ j, -(i j * z j)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hconv : ConvexOn ℝ univ (fun z => f z + q z) :=
    ((hc.add hlin).add_const ((∑ j, i j ^ 2) / 2)).congr (fun z _ => (he z).symm)
  have hdist (j : ι) : |i j - x j| ≤ 1 := by
    change |(⌊x j⌋ : ℝ) - x j| ≤ 1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact sub_le_iff_le_add'.mpr (Int.lt_floor_add_one (x j)).le
  have h := abs_le_of_convex_lattice (f := f) (q := q) (x := x)
    (M := M) (A := (Fintype.card ι : ℝ) / 2)
    (by change q i = 0; simp [q]) (fun z => div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (z j - i j)) (by norm_num))
    hconv
    (fun z hz => by
      dsimp only [q]
      gcongr
      calc
        _ ≤ ∑ j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hz j) 2
        _ = _ := by simp)
    (fun k hk => hM k fun j => by
      have h := abs_add_le ((k j : ℝ) - i j) (i j - x j)
      rw [sub_add_sub_cancel] at h
      exact h.trans (by linarith only [hk j, hdist j]))
  linarith only [h]

/-- Passing from coordinatewise distance to the Euclidean distance in the plane. -/
public theorem plane_dist_le_of_coord {x y : Plane} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ j, |x j - y j| ≤ d) : ‖x - y‖ ≤ 2 * d := by
  have hsq : ‖x - y‖ ^ 2 ≤ 2 * d ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ j : Fin 2, d ^ 2 := Finset.sum_le_sum fun j _ => by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (h j) 2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_nsmul]; ring
  nlinarith only [hsq, norm_nonneg (x - y), hd, sq_nonneg d]

end KPZ.BoundedInputProof
