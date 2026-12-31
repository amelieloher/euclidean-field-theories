module

public import SigmaModel.Statements.Compact.Kernels
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Obs.Classes.SquareTorus

/-! Local path estimates and their summed bound for block Poincaré, P2:L1049. -/

public section

open SigmaModel.Compact
open SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactCovarianceAux

/-- A sum of squared bond differences over bases in a graph ball. -/
noncomputable def localDirichlet {R : ℕ} [NeZero R] (f : Site R R → ℝ)
    (x : Site R R) (d : ℕ) : ℝ :=
  ∑ e : Bond R, if siteDist x e.1 ≤ d then (f e.tip - f e.1) ^ 2 else 0

private theorem localEnergy_nonneg {R : ℕ} [NeZero R] (f : Site R R → ℝ)
    (x : Site R R) (d : ℕ) : 0 ≤ localDirichlet f x d := by
  unfold localDirichlet
  exact Finset.sum_nonneg fun e _ => by split <;> positivity

/-- A squared difference within a graph ball is bounded by its local bond energy. -/
theorem localDifference {R : ℕ} [NeZero R] (f : Site R R → ℝ)
    (x y : Site R R) {d : ℕ} (hd : siteDist x y ≤ d) :
    (f y - f x) ^ 2 ≤ (d : ℝ) ^ 2 * localDirichlet f x d := by
  let l := (coordinatePath (centeredSite (y - x))).length
  have hl : l ≤ d := (path_length x y).trans_le hd
  have hn := (((TorusPaths.proof R R x y).2.2.2.2.2.2.2.2.2 ℝ f).2.2)
  change ‖f y - f x‖ ^ 2 ≤ (l : ℝ) * ∑ j : Fin l, ‖pathIncrement f x y j‖ ^ 2 at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  have hterm (j : Fin l) : pathIncrement f x y j ^ 2 ≤ localDirichlet f x d := by
    let e : Bond R := pathBond x y j
    have h := bond_vertices x y j
    dsimp only at h
    change (if ((coordinatePath (centeredSite (y - x))).get j).2 then
      e.1 = pathVertex x y j ∧ e.1 + step R R e.2 = pathVertex x y (j + 1)
      else e.1 = pathVertex x y (j + 1) ∧ e.1 + step R R e.2 = pathVertex x y j) at h
    have hb : siteDist x e.1 ≤ d := by
      split at h
      · rw [h.1, dist_vertex x y (show (j : ℕ) ≤ l by omega)]
        omega
      · rw [h.1, dist_vertex x y (show (j : ℕ) + 1 ≤ l by omega)]
        omega
    have he : pathIncrement f x y j ^ 2 = (f e.tip - f e.1) ^ 2 := by
      unfold pathIncrement
      dsimp only
      split
      · rfl
      · simp only [e, Bond.tip, neg_sq]
    rw [he]
    unfold localDirichlet
    have ht := Finset.single_le_sum
      (f := fun e : Bond R => if siteDist x e.1 ≤ d then (f e.tip - f e.1) ^ 2 else 0)
      (fun e _ => by split <;> positivity) (Finset.mem_univ e)
    simpa only [ite_eq_left hb] using ht
  calc
    _ ≤ (l : ℝ) * ∑ j : Fin l, pathIncrement f x y j ^ 2 := hn
    _ ≤ (l : ℝ) * ∑ _ : Fin l, localDirichlet f x d :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (Nat.cast_nonneg _)
    _ = (l : ℝ) ^ 2 * localDirichlet f x d := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl) 2)
      (localEnergy_nonneg f x d)

/-- Summing local bond energies counts each bond at most the square-ball volume. -/
theorem sum_localDirichlet {R : ℕ} [NeZero R] (f : Site R R → ℝ) (d : ℕ) :
    ∑ x, localDirichlet f x d ≤ ((2 * d + 1 : ℕ) : ℝ) ^ 2 * dirichlet f := by
  classical
  unfold localDirichlet dirichlet
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  simp only [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hc := Tools.graphBall_card_le (Periods.square R R) e.1 d
  simp only [SquareTorus.graphDist_eq, dist_comm e.1] at hc
  exact_mod_cast hc

end SigmaModel.CompactCovarianceAux
