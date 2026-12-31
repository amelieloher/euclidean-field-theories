module

public import SigmaModel.Statements.Lift.Copy
public import SigmaModel.Proofs.Lift.CopySupport.Geometry

/-!
# Support of copying along the chain

`LiftCopySupport`, L4142 and L4164. Each step scales the previous distance by
the inverse side and adds its own fine range in coarse units and a rounding error.
-/

public section

namespace SigmaModel

private theorem copy_range_sum_succ (i m : ℕ) (l : ℝ) (r : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico i (i + (m + 1)), r j / l ^ (i + (m + 1) - j)) =
      (∑ j ∈ Finset.Ico i (i + m), r j / l ^ (i + m - j)) / l + r (i + m) / l := by
  rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), Finset.sum_div]
  rw [show i + m + 1 - (i + m) = 1 by omega, pow_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.sub_add_comm (Finset.mem_Ico.mp hj).2.le, pow_succ, div_div]

theorem LiftCopySupport.proof : LiftCopySupport.Stmt := by
  intro φ L _ hL
  dsimp only
  intro X i m hc r x hr
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLtwo : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hg := ordinaryGrid_isLawful φ (show 0 < L by omega)
  induction m with
  | zero =>
    simp only [Nat.add_zero, TorusChain.liftAncestor, ancestor, Periods.proj_lift,
      Finset.Ico_self, Finset.sum_empty, add_zero]
    exact (ObsTorus.dist_le (X.per i) (z := 0) (by simp)).trans (by norm_num [euclNorm])
  | succ m ih =>
    let g := fun _ : ℕ => ordinaryGrid φ L
    have hc' : X.IsCompatible g (i + m) := fun j hj => hc j (by omega)
    have hr' : ∀ j ∈ Finset.Ico i (i + m),
        X.liftParentDist (g j) j (x j) (x (j + 1)) ≤ r j := by
      intro j hj
      exact hr j (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩)
    have hi := ih hc' hr'
    have hstep := hc (i + m) (by omega)
    have hh := Tools.blockOf_dist_le_parentDist X (g (i + m)) (i + m) hg hstep
      (X.liftAncestor g i m (x i)) (x (i + m)) (x (i + m + 1))
    rw [← Tools.liftAncestor_succ X g i m hg hstep] at hh
    change (X.per (i + (m + 1))).dist (X.liftAncestor g i (m + 1) (x i))
      (x (i + (m + 1))) ≤ 1 + (X.per (i + m)).dist (X.liftAncestor g i m (x i))
      (x (i + m)) / (L : ℝ) + X.liftParentDist (g (i + m)) (i + m)
        (x (i + m)) (x (i + m + 1)) / (L : ℝ) at hh
    have hlast := hr (i + m) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hprev := div_le_div_of_nonneg_right hi hLpos.le
    have hrad := div_le_div_of_nonneg_right hlast hLpos.le
    refine hh.trans ((add_le_add (add_le_add (le_refl (1 : ℝ)) hprev) hrad).trans ?_)
    rw [copy_range_sum_succ, add_div]
    have hround : (4 : ℝ) / L ≤ 2 := (div_le_iff₀ hLpos).mpr (by linarith)
    linarith only [hround]

end SigmaModel
