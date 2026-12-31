module

public import SigmaModel.Proofs.Exp.Region.Mask

/-!
# Kinetic tails for RegionFree (L1463–L1477, L1501)

Every endpoint of an omitted displacement is in the retained path blocks.
The mask at the initiating bond reads only the short surrounding stencil.
-/

public section

namespace SigmaModel.ExpRegion.ReadContext

open ExpMarginals Bg.Polymer
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')

private theorem path_end (x y : Lattice) : y ∈ pathSites x y := by
  classical
  simp [pathSites,Finset.mem_Icc]

private theorem bondPath_base (e f : EdgeOf Lattice) : f.1 ∈ bondPathSites e f := by
  unfold bondPathSites
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (path_end e.1 f.1)))

private theorem bondPath_tip (e f : EdgeOf Lattice) : f.1 + unitStep f.2 ∈ bondPathSites e f := by
  unfold bondPathSites
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (path_end e.1 (f.1 + unitStep f.2))))

include h

/-- The midpoint of a bond receiving a nonzero anchor weight is close to the anchor centre. -/
theorem end_close {e : EdgeOf G} {o : G'}
    (he : endWeight X.g X.T X.T' e o ≠ 0) :
    Close X.T (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace e) (X.M / 32 : ℝ) := by
  classical
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast h.grid.side_pos
  have he' : X.T.blockOf X.g X.T' e.1 = o ∨ X.T.blockOf X.g X.T' (X.T.tip e) = o := by
    by_contra! hn
    exact he (by simp [endWeight,hn.1,hn.2])
  rcases he' with h₁ | h₂
  · have hc := site_parent h.grid h.coarse e.1
    rw [h₁] at hc
    exact (hc.symm.trans (fine_base X.T e).symm).mono (by linarith [h.scale])
  · have hc := site_parent h.grid h.coarse (X.T.tip e)
    rw [h₂] at hc
    exact (hc.symm.trans (fine_tip X.T e).symm).mono (by linarith [h.scale])

theorem coarse_end_close {e : EdgeOf G'} {o : G'}
    (he : coarseEndWeight X.T' e o ≠ 0) :
    Close X.T (X.g.blockPlace (X.T'.lift o)) (coarsePos X e) (X.M / 32 : ℝ) := by
  classical
  have he' : e.1 = o ∨ X.T'.tip e = o := by
    by_contra! hn
    exact he (by simp [coarseEndWeight,hn.1,hn.2])
  rcases he' with h₁ | h₂
  · rw [← h₁]
    exact (coarse_base (T := X.T) h.grid e).symm.mono (by linarith [h.scale])
  · rw [← h₂]
    exact (coarse_tip h.grid h.coarse e).symm.mono (by linarith [h.scale])

theorem tailInSummand_eq {P : Finset G'} (hP : P ⊆ U)
    (e : EdgeOf G) (f : EdgeOf Lattice × EdgeOf Lattice) :
    X.tailInSummand sB P e f = X.tailInSummand sS P e f := by
  classical
  unfold StepOn.tailInSummand
  dsimp only
  split
  · rename_i he
    have hr (z : Lattice)
        (hz : z ∈ bondPathSites (X.T.lift e.1,e.2) f.1 ∪
          bondPathSites (X.T.lift e.1,e.2) f.2) : X.T.proj z ∈ X.sites U := by
      apply (sites_mem X h.grid h.coarse _ _).mpr
      apply hP
      rw [← he.1]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨z,hz,rfl⟩,rfl⟩
    have hdiff (g : EdgeOf Lattice)
        (hg : ∀ z ∈ bondPathSites (X.T.lift e.1,e.2) g,
          z ∈ bondPathSites (X.T.lift e.1,e.2) f.1 ∪
            bondPathSites (X.T.lift e.1,e.2) f.2) :
        X.T.diff q (X.T.projEdge g) = X.T.diff q' (X.T.projEdge g) := by
      have h₁ := hr _ (hg _ (bondPath_base _ _))
      have h₂ := hr _ (hg _ (bondPath_tip _ _))
      have ht : X.T.tip (X.T.projEdge g) = X.T.proj (g.1 + unitStep g.2) := by
        simp [Periods.tip,Periods.projEdge,Periods.step]
      unfold Periods.diff
      rw [ht, h.localQ _ h₂]
      exact congrArg (fun p : Sph n => (q' (X.T.proj (g.1 + unitStep g.2)) : Amb n) - p)
        (h.localQ _ h₁)
    rw [hdiff f.1 (fun z hz => Finset.mem_union_left _ hz),
      hdiff f.2 (fun z hz => Finset.mem_union_right _ hz)]
  · rfl

theorem tailIn_eq {o : G'} {P : Finset G'} {r : Fin 3}
    (hl : StepLabel.term .tail o P r ∈ C)
    (hu : 0 < X.u) (hR : 0 < X.S.rStar)
    (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
    X.tailIn sB o P = X.tailIn sS o P := by
  classical
  have ha := core_of_place X hl (o := o) (by simp [StepOn.place])
  have hP : P ⊆ U := fun Y hY => h.place_read hl (by simp [StepOn.place,hY])
  unfold StepOn.tailIn
  calc
    _ = ∑ e ∈ X.edges S, endWeight X.g X.T X.T' e o * (X.T.mask X.S.rStar X.u q e / 2) *
        ∑' f, X.tailInSummand sB P e f := by
      symm
      apply Finset.sum_subset (edges_mono X h.region)
      intro e he hes
      have hz : endWeight X.g X.T X.T' e o = 0 := by
        by_contra hn
        exact hes (edges_mono X h.read_subset
          (h.edge_read ha ((h.end_close hn).mono (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))))
      simp [hz]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hz : endWeight X.g X.T X.T' e o = 0
      · simp [hz]
      · rw [h.mask_eq ha ((h.end_close hz).mono
          (by linarith [Nat.cast_nonneg (α := ℝ) X.M])) hu hR hradius,
          tsum_congr (h.tailInSummand_eq hP e)]

theorem tailOut_eq {o : G'} {P : Finset G'} {r : Fin 3}
    (hl : StepLabel.term .tail o P r ∈ C) :
    X.tailOut sB o P = X.tailOut sS o P := by
  classical
  have ha := core_of_place X hl (o := o) (by simp [StepOn.place])
  unfold StepOn.tailOut
  apply Eq.symm
  apply Finset.sum_subset (coarse_edges_mono X h.region)
  intro e he hes
  have hz : coarseEndWeight X.T' e o = 0 := by
    by_contra hn
    exact hes (coarse_edges_mono X h.read_subset
      (h.coarse_edge_read ha ((h.coarse_end_close hn).mono
        (by linarith [Nat.cast_nonneg (α := ℝ) X.M]))))
  simp [hz]

end SigmaModel.ExpRegion.ReadContext

