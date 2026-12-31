module

public import SigmaModel.Proofs.Exp.WeightSplit.RowData

/-!
# Local energy and chart factors for WeightSplit (L1433–L1456, L1501–L1505)

The quadratic energy on the common region is independent of the remote marks.
Each local term only uses the affine rows and tests near its own origin.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem coarse_step_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (o : G') (i : Fin 2) :
    Close X.T (X.g.blockPlace (X.T'.lift o))
      (X.g.blockPlace (X.T'.lift (o + X.T'.step i))) (2 * X.g.side) := by
  have he := (coarse_base (T := X.T) hg (o,i)).symm.trans (coarse_tip (T := X.T) hg hc (o,i))
  convert he using 1 <;> first | rfl | simp [Periods.tip] | ring

theorem plaquette_corner_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (Y o : G') (ho : cornerWeight X.T' Y o ≠ 0) :
    Close X.T (X.g.plaquettePlace (X.T'.lift Y)) (X.g.blockPlace (X.T'.lift o))
      (5 * X.g.side) := by
  have hbase : Close X.T (X.g.plaquettePlace (X.T'.lift Y))
      (X.g.blockPlace (X.T'.lift Y)) X.g.side := by
    apply Close.plane
    have he : X.g.plaquettePlace (X.T'.lift Y) - X.g.blockPlace (X.T'.lift Y) =
        X.g.mat *ᵥ (fun _ => 1) := by
      have hf : (fun ν => 2 * X.T'.lift Y ν + 1) =
          2 • X.T'.lift Y + (fun _ => 1) := by
        funext i
        simp
      unfold StepGrid.plaquettePlace StepGrid.blockPlace
      rw [hf, Matrix.mulVec_add, Matrix.mulVec_smul]
      funext i
      simp
    rw [placeDist, he, ObsTorus.norm_mat hg]
    have hle : euclNorm (fun _ => 1) ≤ 2 := by unfold euclNorm; norm_num
    linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) X.g.side)]
  have hcases : Y = o ∨ Y + X.T'.step 0 = o ∨ Y + X.T'.step 1 = o ∨
      Y + X.T'.step 0 + X.T'.step 1 = o := by
    by_contra! hn
    exact ho (by simp [cornerWeight, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2])
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hbase.mono (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
  · exact (hbase.trans (coarse_step_close X hg hc Y 0)).mono (by
      linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
  · exact (hbase.trans (coarse_step_close X hg hc Y 1)).mono (by
      linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
  · exact ((hbase.trans (coarse_step_close X hg hc Y 0)).trans
      (coarse_step_close X hg hc (Y + X.T'.step 0) 1)).mono (by
      linarith [Nat.cast_nonneg (α := ℝ) X.g.side])

private theorem fine_origin_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (e : EdgeOf G) (o : G') (ho : endWeight X.g X.T X.T' e o ≠ 0) :
    Close X.T (X.g.blockPlace (X.T'.lift o)) (X.T.bondPlace e) (1 + X.g.side) := by
  have hcases : X.T.blockOf X.g X.T' e.1 = o ∨
      X.T.blockOf X.g X.T' (X.T.tip e) = o := by
    by_contra! hn
    exact ho (by simp [endWeight, hn.1, hn.2])
  rcases hcases with rfl | rfl
  · exact ((fine_base X.T e).trans (site_parent hg hc e.1)).symm
  · exact ((fine_tip X.T e).trans (site_parent hg hc (X.T.tip e))).symm

private theorem coarse_origin_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (e : EdgeOf G') (o : G') (ho : coarseEndWeight X.T' e o ≠ 0) :
    Close X.T (X.g.blockPlace (X.T'.lift o)) (coarsePos X e) X.g.side := by
  have hcases : e.1 = o ∨ X.T'.tip e = o := by
    by_contra! hn
    exact ho (by simp [coarseEndWeight, hn.1, hn.2])
  rcases hcases with rfl | rfl
  · exact (coarse_base (T := X.T) hg e).symm
  · exact (coarse_tip (T := X.T) hg hc e).symm

variable {X} {C D : Finset (StepLabel G G')}
  (h : LocalData X C D (readBlocks X C))

local notation "S" => supportUnion X.supp C
local notation "B" => S ∪ supportUnion X.supp D
local notation "m" => StepOn.patternOf C
local notation "mU" => StepOn.patternOf (C ∪ D)

include h

variable {o : G'} {r : Fin 3} (hl : StepLabel.term .loc o ∅ r ∈ C)
  (V : Config G' n) (q : Config G n)

local notation "stU" => StepState.mk B mU V q
local notation "stC" => StepState.mk B m V q

include hl

private theorem hFine :
      (∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
        ∑ i, X.rowFar stU (Sum.inl (i,e))) =
      ∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
        ∑ i, X.rowFar stC (Sum.inl (i,e)) := by
  have hp : o ∈ X.place (.term .loc o ∅ r) := by simp [StepOn.place]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : endWeight X.g X.T X.T' e o = 0
  · simp [he]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hrow : Core X C (rowPos X (.inl (i,e))) := by
      refine ⟨_,hl,o,hp,?_⟩
      simp [StepLabel.IsMark, rowPos, rowPlace]
      exact (fine_origin_close X h.grid h.coarse e o he).mono (by
        have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast h.grid.side_pos
        linarith [h.scale])
    exact rowFar_same h hrow V q


private theorem hBlock :
      (∑ Y ∈ (B).filter (· = o), X.rowFar stU (Sum.inr Y)) =
        ∑ Y ∈ (B).filter (· = o), X.rowFar stC (Sum.inr Y) := by
  have hp : o ∈ X.place (.term .loc o ∅ r) := by simp [StepOn.place]
  have hcore : Core X C (X.g.blockPlace (X.T'.lift o)) := core_place X hl hp
  apply Finset.sum_congr rfl
  intro Y hY
  have hY' : Y = o := (Finset.mem_filter.mp hY).2
  subst Y
  exact rowFar_same h (r := Sum.inr o) hcore V q


private theorem hBond : (∑ f : X.T'.bondsIn B, coarseEndWeight X.T' f.1 o * X.bondFar stU f) =
      ∑ f : X.T'.bondsIn B, coarseEndWeight X.T' f.1 o * X.bondFar stC f := by
  have hp : o ∈ X.place (.term .loc o ∅ r) := by simp [StepOn.place]
  have ho : o ∈ S := Finset.mem_biUnion.mpr
    ⟨_, hl, place_subset_support X h.grid h.coarse _ hp⟩
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : coarseEndWeight X.T' e.val o = 0
  · simp [he]
  · congr 1
    have hnear := near_union_iff X h.grid h.coarse h.scale h.disj ho
      ((coarse_origin_close X h.grid h.coarse e o he).symm.mono (by
        linarith [h.scale, Nat.cast_nonneg (α := ℝ) X.g.side])) (t := 5) (by norm_num)
    simp only [StepOn.bondFar, StepOn.beyond, coarsePos] at hnear ⊢
    rw [hnear]


private theorem hPlaq :
    (∑ Y : X.T'.plaquettesIn B, cornerWeight X.T' Y.1 o * X.plaquetteFar stU Y) =
      ∑ Y : X.T'.plaquettesIn B, cornerWeight X.T' Y.1 o * X.plaquetteFar stC Y := by
  have hp : o ∈ X.place (.term .loc o ∅ r) := by simp [StepOn.place]
  have ho : o ∈ S := Finset.mem_biUnion.mpr
    ⟨_, hl, place_subset_support X h.grid h.coarse _ hp⟩
  apply Finset.sum_congr rfl
  intro Y _
  by_cases hY : cornerWeight X.T' Y.val o = 0
  · simp [hY]
  · congr 1
    have hnear := near_union_iff X h.grid h.coarse h.scale h.disj ho
      ((plaquette_corner_close X h.grid h.coarse Y o hY).mono (by
        linarith [h.scale, Nat.cast_nonneg (α := ℝ) X.g.side])) (t := 5) (by norm_num)
    simp only [StepOn.plaquetteFar, StepOn.beyond, hnear]


private theorem hJ :
      (∑ x ∈ (X.free B mU).filter (fun x => X.T.blockOf X.g X.T' x = o),
        X.beyond mU 14 (X.T.sitePlace x) (Real.log (inner ℝ (X.parent V x : Amb n) (q x)))) =
      ∑ x ∈ (X.free B m).filter (fun x => X.T.blockOf X.g X.T' x = o),
        X.beyond m 14 (X.T.sitePlace x) (Real.log (inner ℝ (X.parent V x : Amb n) (q x))) := by
  have hp : o ∈ X.place (.term .loc o ∅ r) := by simp [StepOn.place]
  have ho : o ∈ S := Finset.mem_biUnion.mpr
    ⟨_, hl, place_subset_support X h.grid h.coarse _ hp⟩
  apply Finset.sum_congr
  · ext x
    simp only [StepOn.free, Finset.mem_filter]
    by_cases hx : X.T.blockOf X.g X.T' x = o
    · have ho' : X.T.blockOf X.g X.T' x ∈ S := hx.symm ▸ ho
      simp [hx, near_site_union_iff X h.grid h.coarse h.scale h.disj ho' (t := 3) (by norm_num)]
    · simp [hx]
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have ho' : X.T.blockOf X.g X.T' x ∈ S := hx'.symm ▸ ho
    simp only [StepOn.beyond,
      near_site_union_iff X h.grid h.coarse h.scale h.disj ho' (t := 14) (by norm_num)]


theorem loc_union_eq : X.locExp stU o = X.locExp stC o := by
  unfold StepOn.locExp
  change -X.b * ((∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
      ∑ i, X.rowFar stU (Sum.inl (i,e))) +
      (∑ Y ∈ (B).filter (· = o), X.rowFar stU (Sum.inr Y)) +
      (∑ f : X.T'.bondsIn B, coarseEndWeight X.T' f.1 o * X.bondFar stU f) +
      (∑ Y : X.T'.plaquettesIn B, cornerWeight X.T' Y.1 o * X.plaquetteFar stU Y)) - _ =
    _
  rw [hFine h hl V q, hBlock h hl V q, hBond h hl V q, hPlaq h hl V q]
  rw [hJ h hl V q]

end SigmaModel.ExpWeightSplit



