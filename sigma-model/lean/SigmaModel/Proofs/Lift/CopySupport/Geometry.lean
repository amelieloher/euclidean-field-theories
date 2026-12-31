module

public import SigmaModel.Defs.Lift.Chords
public import SigmaModel.Proofs.Obs.Trace.RowEstimates
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Parent distance on compatible quotients

Geometry for `LiftCopySupport` (L4142, L4164).
The rounded parent of a reference site differs from a target block by at most the
fine distances in coarse units plus one block of rounding error.
-/

public section

namespace SigmaModel.Tools

/-- Distances to a target block after rounding a reference site, for any lawful grid. -/
theorem blockOf_dist_le_parentDist (X : TorusChain) (g : StepGrid) (i : ℕ)
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (a x : X.Grp i) (Y : X.Grp (i + 1)) :
    (X.per (i + 1)).dist ((X.per i).blockOf g (X.per (i + 1)) a) Y ≤
      1 + (X.per i).dist a x / g.side + X.liftParentDist g i x Y / g.side := by
  let T := X.per i
  let Q := X.per (i + 1)
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  obtain ⟨d, hd, he⟩ := ObsTorus.exists_shortest T a x
  let z := T.lift x - d
  have hz : T.proj z = a := by
    simp [z, T.proj_lift, hd]
  have hblock := DriftHighPrediction.blockOf_project hg hc z
  rw [hz] at hblock
  have hdiff : T.lift x - z = d := by simp [z]
  let D := Q.dist (T.blockOf g Q a) Y
  change D ≤ 1 + T.dist a x / g.side + X.liftParentDist g i x Y / g.side
  have h : (D - (1 + T.dist a x / g.side)) * g.side ≤
      X.liftParentDist g i x Y := by
    let _ : Nonempty {v : Lattice // Q.proj v = Y} := ⟨⟨Q.lift Y, Q.proj_lift Y⟩⟩
    apply le_ciInf
    intro v
    have hp : D ≤ euclNorm (v.val - g.index z) := by
      change Q.dist (T.blockOf g Q a) Y ≤ _
      rw [hblock]
      apply ObsTorus.dist_le Q
      rw [map_sub, v.property]
    have ht := ObsTrace.ancestor_distance g hg (T.lift x) z v.val
    rw [hdiff, he] at ht
    apply (le_div_iff₀ hs).mp
    linarith only [hp, ht]
  have h' := (le_div_iff₀ hs).mpr h
  linarith only [h']

/-- Taking one more ancestor is the same as taking the parent of the previous ancestor. -/
theorem liftAncestor_succ (X : TorusChain) (g : ℕ → StepGrid) (i m : ℕ)
    (hg : (g (i + m)).IsLawful)
    (hc : (X.per (i + m)).IsCoarse (g (i + m)) (X.per (i + m + 1)))
    (x : X.Grp i) :
    X.liftAncestor g i (m + 1) x =
      (X.per (i + m)).blockOf (g (i + m)) (X.per (i + m + 1))
        (X.liftAncestor g i m x) := by
  unfold TorusChain.liftAncestor
  rw [ancestor]
  exact (DriftHighPrediction.blockOf_project hg hc _).symm

end SigmaModel.Tools
