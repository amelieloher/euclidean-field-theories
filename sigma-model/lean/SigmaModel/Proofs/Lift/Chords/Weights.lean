module

public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! Exponential mass of the chords at L3986 and L4276–L4281. -/

public section

open scoped Matrix

namespace SigmaModel.LiftChordProof

open Tools

theorem parentDist_eq_place (X : TorusChain) (g : StepGrid) (i : ℕ)
    (hc : (X.per i).IsCoarse g (X.per (i + 1))) (x : X.Grp i) (Y : X.Grp (i + 1)) :
    X.liftParentDist g i x Y =
      (X.per i).placeDist ((X.per i).sitePlace x) (g.blockPlace ((X.per (i + 1)).lift Y)) := by
  let T := X.per i
  let U := X.per (i + 1)
  let : Nonempty {z : Lattice // U.proj z = Y} := ⟨⟨U.lift Y, U.proj_lift Y⟩⟩
  apply le_antisymm
  · obtain ⟨p, hp, he⟩ := place_attained T (T.sitePlace x) (g.blockPlace (U.lift Y))
    obtain ⟨v, hv, rfl⟩ := (hc _).mp hp
    have hz : U.proj (U.lift Y - v) = Y := by
      rw [map_sub, U.proj_lift, show U.proj v = 0 from hv, sub_zero]
    refine (parentDist_le X g i x Y (U.lift Y - v) hz).trans_eq ?_
    rw [← he]
    have h : T.sitePlace x - g.blockPlace (U.lift Y) + 2 • (g.mat *ᵥ v) =
        2 • T.lift x - g.blockPlace (U.lift Y - v) := by
      rw [Periods.sitePlace, block_place_eq, block_place_eq, Matrix.mulVec_sub]
      abel
    rw [h, centre_distance]
    ring
  · unfold TorusChain.liftParentDist
    apply le_ciInf
    intro z
    change T.placeDist (T.sitePlace x) (g.blockPlace (U.lift Y)) ≤ g.centreDist (T.lift x) z
    have hproj : U.proj (z : Lattice) = Y := z.property
    have he := block_place_project hc (z : Lattice) (T.sitePlace x)
    change T.placeDist (g.blockPlace (U.lift (U.proj z))) (T.sitePlace x) = _ at he
    rw [hproj] at he
    rw [placeDist_symm T (T.sitePlace x), he, placeDist_symm]
    refine (place_le_zero T _ _).trans_eq ?_
    rw [Periods.sitePlace, centre_distance]
    ring

theorem parentDist_lower (X : TorusChain) {g : StepGrid} (hg : g.IsLawful) (i : ℕ)
    (hc : (X.per i).IsCoarse g (X.per (i + 1))) (x : X.Grp i) (Y : X.Grp (i + 1)) :
    (X.per (i + 1)).dist ((X.per i).blockOf g (X.per (i + 1)) x) Y * g.side ≤
      X.liftParentDist g i x Y + g.side := by
  rw [parentDist_eq_place X g i hc]
  let T := X.per i
  let U := X.per (i + 1)
  let P := g.blockPlace (U.lift (T.blockOf g U x))
  let Q := g.blockPlace (U.lift Y)
  have h := placeDist_triangle T P (T.sitePlace x) Q
  change T.placeDist (g.blockPlace (U.lift (T.blockOf g U x))) (g.blockPlace (U.lift Y)) ≤ _ at h
  rw [block_place_dist hg T U hc] at h
  have hnear : T.placeDist P (T.sitePlace x) ≤ g.side := by
    rw [placeDist_symm]
    exact place_near_parent hg T U hc x
  change U.dist (T.blockOf g U x) Y * g.side ≤ T.placeDist (T.sitePlace x) Q + g.side
  linarith

private theorem exp_mass {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) {a : ℝ} (ha : 0 < a) (x : G) :
    ∑ y, Real.exp (-a * T.dist x y) ≤ DriftHighPrediction.latticeExpSum a := by
  simpa only [tsum_fintype] using (DriftHighPrediction.dist_exp_mass T ha x).2

/-- Uniform sum of the output-centre weights, for an arbitrary lawful grid. -/
theorem parentWeight_mass (X : TorusChain) {g : StepGrid} (hg : g.IsLawful) (i : ℕ)
    (hc : (X.per i).IsCoarse g (X.per (i + 1))) {a : ℝ} (ha : 0 < a) (x : X.Grp i) :
    ∑ Y, Real.exp (-a * X.liftParentDist g i x Y) ≤
      Real.exp (a * g.side) * DriftHighPrediction.latticeExpSum a := by
  let T := X.per i
  let U := X.per (i + 1)
  let o := T.blockOf g U x
  have hside : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  calc
    _ ≤ ∑ Y, Real.exp (a * g.side) * Real.exp (-a * U.dist o Y) := by
      apply Finset.sum_le_sum
      intro Y _
      rw [← Real.exp_add, Real.exp_le_exp]
      have hdist := dist_nonneg U o Y
      have h := parentDist_lower X hg i hc x Y
      have h' : U.dist o Y ≤ X.liftParentDist g i x Y + g.side :=
        (by simpa using mul_le_mul_of_nonneg_left hside hdist :
          U.dist o Y ≤ U.dist o Y * g.side).trans h
      nlinarith only [mul_le_mul_of_nonneg_left h' ha.le]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (exp_mass U ha o) (Real.exp_nonneg _)

/-- Each spatial bond weight has two coordinate directions. -/
theorem edgeWeight_mass {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) {a : ℝ} (ha : 0 < a) (x : G) :
    ∑ e : EdgeOf G, Real.exp (-a * T.dist x e.1) ≤
      2 * DriftHighPrediction.latticeExpSum a := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (exp_mass T ha x) (by norm_num)

theorem parentEdgeWeight_mass (X : TorusChain) {g : StepGrid} (hg : g.IsLawful) (i : ℕ)
    (hc : (X.per i).IsCoarse g (X.per (i + 1))) {a : ℝ} (ha : 0 < a) (x : X.Grp i) :
    ∑ e : EdgeOf (X.Grp (i + 1)), Real.exp (-a * X.liftParentDist g i x e.1) ≤
      2 * (Real.exp (a * g.side) * DriftHighPrediction.latticeExpSum a) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (parentWeight_mass X hg i hc ha x) (by norm_num)

end SigmaModel.LiftChordProof
