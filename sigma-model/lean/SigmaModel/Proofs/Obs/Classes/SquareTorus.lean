module

public import SigmaModel.Statements.Obs.Density

/-!
# SquareTorus (paper, L1032–L1094)

The graph distance and load, masked energy, and polynomial sums agree on a square torus.
The distance and formula proofs are adapted from the project's earlier development.
-/

public section

open scoped Matrix

namespace SigmaModel

namespace SquareTorus

variable {n l : ℕ}

abbrev squarePeriods (l : ℕ) : Periods (Site l l) := Periods.square l l

theorem step_eq (μ : Fin 2) : (squarePeriods l).step μ = step l l μ := by
  fin_cases μ <;> simp [Periods.step, Periods.square, unitStep, step]

theorem tip_eq (e : Bond l) : (squarePeriods l).tip e = e.tip := by
  simp only [Periods.tip, Bond.tip, step_eq]

theorem diff_eq (q : Config (Site l l) n) (e : Bond l) :
    (squarePeriods l).diff q e = bondDiff q e := by
  simp only [Periods.diff, bondDiff, tip_eq]

theorem sites_eq (X : Finset (Bond l)) : (squarePeriods l).sites X = bondSites X := by
  classical
  ext x
  simp only [Periods.sites, bondSites, Finset.mem_union, Finset.mem_image, tip_eq]

private theorem natAbs_le (a : ZMod l) (z : ℤ) (h : (z : ZMod l) = a) :
    a.valMinAbs.natAbs ≤ z.natAbs := by
  subst h
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact le_of_eq rfl
  · have : NeZero l := ⟨hl.ne'⟩
    exact ZMod.natAbs_min_of_le_div_two l _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)

theorem siteDist_comm (x y : Site l l) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub y.1, ← neg_sub y.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

theorem graphDist_eq (x y : Site l l) : (squarePeriods l).graphDist x y = siteDist x y := by
  rw [siteDist_comm]
  apply le_antisymm
  · exact Nat.sInf_le ⟨![(y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs],
      Prod.ext (by simp [Periods.square]) (by simp [Periods.square]), rfl⟩
  · refine le_csInf ⟨_, (squarePeriods l).lift (y - x), (squarePeriods l).proj_lift _, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact add_le_add (natAbs_le _ _ (congrArg Prod.fst hz)) (natAbs_le _ _ (congrArg Prod.snd hz))


theorem load_eq (M : ℕ) (P : Finset (Site l l)) : (squarePeriods l).load M P = load M P := by
  simp only [Periods.load, load, Periods.HasLoad, HasLoad, graphDist_eq]

theorem energy_eq (S : StepGeometry) (i : ℕ) (u : ℝ) [NeZero l]
    (q : Config (Site l l) n) : (squarePeriods l).energy S i u q = maskedEnergy S i u q := by
  classical
  unfold Periods.energy maskedEnergy Periods.mask
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [diff_eq, ite_mul, one_mul, zero_mul]
  rfl

theorem polySum_eq (a : PolyCoef) (b u : ℝ) [NeZero l] (q : Config (Site l l) n) :
    (squarePeriods l).polySum Finset.univ a b u q = polySum a b u q := by
  unfold Periods.polySum polySum polyTermOn polyTerm
  rfl

end SquareTorus

theorem SquareTorus.proof : SquareTorus.Stmt := by
  intro n w _ _
  exact ⟨SquareTorus.load_eq, fun q =>
    ⟨fun S i u => SquareTorus.energy_eq S i u q, fun a b u => SquareTorus.polySum_eq a b u q⟩⟩

end SigmaModel
