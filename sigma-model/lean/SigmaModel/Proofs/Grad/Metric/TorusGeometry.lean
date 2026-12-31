module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-!
# Torus estimates for GradMetricEquivalence

The shortest-path bound and directed neighbour count used at P2:L3451–3455.
-/

public section

namespace SigmaModel.GradMetricEquivalence

open Bg Bg.PathGeometry

/-- A bound on positive unit steps gives a bound along any shortest torus path. -/
theorem norm_sub_le_siteDist_mul {t w : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : Site t w → E) {u : ℝ}
    (h : ∀ x i, ‖f (x + step t w i) - f x‖ ≤ u) (x y : Site t w) :
    ‖f y - f x‖ ≤ (siteDist x y : ℝ) * u := by
  rw [← sum_pathIncrement f x y]
  refine (norm_sum_le _ _).trans ?_
  have hb (j : Fin (coordinatePath (centeredSite (y - x))).length) :
      ‖pathIncrement f x y j‖ ≤ u := by
    unfold pathIncrement
    split <;> simpa only [norm_neg] using h (pathBond x y j).1 (pathBond x y j).2
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, path_length] using
    Finset.sum_le_card_nsmul Finset.univ (fun j => ‖pathIncrement f x y j‖) u
      (fun j _ => hb j)

/-- A torus site has at most four distinct sites at graph distance one. -/
theorem card_siteDist_eq_one_le {t w : ℕ} [NeZero t] [NeZero w] (x : Site t w) :
    (Finset.univ.filter fun y => siteDist x y = 1).card ≤ 4 := by
  classical
  let neighbour (i : Fin 2 × Bool) := x + if i.2 then step t w i.1 else -step t w i.1
  refine (Finset.card_le_card (t := Finset.univ.image neighbour) ?_).trans
    (Finset.card_image_le.trans ?_)
  · intro y hy
    have hlen := (path_length x y).trans (Finset.mem_filter.mp hy).2
    let j : Fin (coordinatePath (centeredSite (y - x))).length := ⟨0, by omega⟩
    have h := vertex_succ x y j
    change pathVertex x y 1 =
      pathVertex x y 0 + reduceSite t w (signedStep
        ((coordinatePath (centeredSite (y - x))).get j)) at h
    rw [vertex_zero, ← hlen, vertex_end, reduce_signed] at h
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩
  · norm_num [Fintype.card_prod]

/-- A nonnegative constant summed over the directed neighbours costs at most four copies. -/
theorem sum_siteDist_eq_one_const_le {t w : ℕ} [NeZero t] [NeZero w]
    (x : Site t w) {c : ℝ} (hc : 0 ≤ c) :
    (∑ y, if siteDist x y = 1 then c else 0) ≤ 4 * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_siteDist_eq_one_le x) hc

end SigmaModel.GradMetricEquivalence
