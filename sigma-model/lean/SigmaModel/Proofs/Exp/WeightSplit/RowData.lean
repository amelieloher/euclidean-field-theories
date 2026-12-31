module

public import SigmaModel.Proofs.Exp.WeightSplit.ReadGeometry

/-!
# Local row values for WeightSplit (L1433–L1456, L1501–L1505)

Only nonzero row entries are retained in affine sums;
their site arguments and means are inside the read set.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

variable {X} {C D : Finset (StepLabel G G')}
  (h : LocalData X C D (readBlocks X C))

local notation "S" => supportUnion X.supp C
local notation "T" => supportUnion X.supp D
local notation "B" => S ∪ T
local notation "m" => StepOn.patternOf C
local notation "mU" => StepOn.patternOf (C ∪ D)
local notation "s" => StepState.mk B mU
local notation "t" => StepState.mk B m

include h

theorem row_site {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r)) {x : G}
    (hx : X.rowK r x ≠ 0) : x ∈ X.sites (readBlocks X C) :=
  site_read X h.grid h.coarse h.scale hr ((row_close X h.grid h.coarse h.avg hx).mono (by
    have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast h.grid.side_pos
    linarith [h.scale, cut_le X, range_le X]))

theorem affine_same {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r))
    (V : Config G' n) (q : Config G n) :
    X.affine (s V q) r = X.affine (t V q) r := by
  have hf := fixed_eq X h.grid h.coarse h.scale
    (Finset.subset_union_left : S ⊆ B)
  have hfd : Disjoint (X.fixed S m) (X.fixed T (StepOn.patternOf D)) :=
    (sites_disjoint X h.grid h.coarse h.disj).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hz : ∀ z ∈ X.fixed T (StepOn.patternOf D), X.rowK r z = 0 := by
    intro z hz
    by_contra hn
    have hzs := sites_mono X (read_subset X h.grid h.scale C) (row_site h hr hn)
    exact Finset.disjoint_left.mp (sites_disjoint X h.grid h.coarse h.disj)
      hzs (Finset.mem_filter.mp hz).1
  unfold StepOn.affine
  rw [fixed_union X h.grid h.coarse h.scale h.disj, hf, Finset.sum_union hfd]
  have hzero : (∑ z ∈ X.fixed T (StepOn.patternOf D),
      (X.rowK r z * X.cutA (X.turnSq V q z)) • X.coord V q z) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz'
    rw [hz z hz', zero_mul, zero_smul]
  change X.phys B (X.parent V) V r +
      ((∑ z ∈ X.fixed S m, (X.rowK r z * X.cutA (X.turnSq V q z)) • X.coord V q z) +
      (∑ z ∈ X.fixed T (StepOn.patternOf D),
        (X.rowK r z * X.cutA (X.turnSq V q z)) • X.coord V q z)) =
    X.phys B (X.parent V) V r +
      ∑ z ∈ X.fixed S m, (X.rowK r z * X.cutA (X.turnSq V q z)) • X.coord V q z
  rw [hzero, add_zero]

theorem affineAt_same {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r))
    (V : Config G' n) (q : Config G n) (z z' : G → Amb n)
    (hz : ∀ x ∈ X.sites (readBlocks X C), z x = z' x) :
    X.affineAt (s V q) z r = X.affineAt (t V q) z' r := by
  let E (a : Finset (Mark G G')) := (X.free B a).filter fun x => X.rowK r x ≠ 0
  have hE : E mU = E m := by
    ext x
    simp only [E, Finset.mem_filter]
    exact and_congr_left fun hn => h.free_eq (row_site h hr hn)
  have hsum (a : Finset (Mark G G')) (v : G → Amb n) :
      (∑ x ∈ X.free B a, X.rowK r x • v x) = ∑ x ∈ E a, X.rowK r x • v x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    have hn : X.rowK r x = 0 := by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨hx, hn⟩)
    simp [hn]
  unfold StepOn.affineAt
  rw [affine_same h hr V q]
  change (∑ x ∈ X.free B mU, X.rowK r x • z x) + X.affine (t V q) r =
    (∑ x ∈ X.free B m, X.rowK r x • z' x) + X.affine (t V q) r
  rw [hsum mU z, hsum m z']
  congr 1
  refine Finset.sum_congr hE fun x hx => ?_
  rw [hz x (row_site h hr (Finset.mem_filter.mp hx).2)]

theorem rowRest_same {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r))
    (V : Config G' n) (q : Config G n) :
    X.rowRest (s V q) r = X.rowRest (t V q) r := by
  unfold StepOn.rowRest
  rw [affineAt_same h hr V q (X.coord V q) (X.coord V q) (fun _ _ => rfl)]

theorem rowStat_same {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r))
    (V : Config G' n) (q : Config G n) :
    X.rowStat (s V q) r = X.rowStat (t V q) r := by
  unfold StepOn.rowStat StepOn.resid
  rw [affineAt_same h hr V q (X.mu (s V q)) (X.mu (t V q))
    (fun x hx => h.mean_eq hx V q)]

theorem near_row_same {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r))
    {v : ℝ} (hv : v ≤ 20) :
    X.Near mU v (rowPos X r) ↔ X.Near m v (rowPos X r) := by
  have hy : ∃ o ∈ readBlocks X C,
      Close X.T (rowPos X r) (X.g.blockPlace (X.T'.lift o)) X.M := by
    cases r with
    | inl re =>
      let o := X.T.blockOf X.g X.T' re.2.1
      have hc' := ((fine_base X.T re.2).trans (site_parent h.grid h.coarse re.2.1)).mono (by
        have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast h.grid.side_pos
        linarith [h.scale] : 1 + (X.g.side : ℝ) ≤ X.M)
      exact ⟨o, block_read X h.grid h.coarse hr hc', hc'⟩
    | inr o =>
      have hc' : Close X.T (rowPos X (.inr o)) (X.g.blockPlace (X.T'.lift o)) X.M := by
        exact ⟨0, map_zero _, by simp [rowPos, rowPlace, euclNorm]⟩
      exact ⟨o, block_read X h.grid h.coarse hr hc', hc'⟩
  obtain ⟨o, ho, hc'⟩ := hy
  exact near_union_iff X h.grid h.coarse h.scale h.disj
    (read_subset X h.grid h.scale C ho) hc' hv

theorem rowFar_same {r : RowOf G ⊕ G'} (hr : Core X C (rowPos X r))
    (V : Config G' n) (q : Config G n) :
    X.rowFar (s V q) r = X.rowFar (t V q) r := by
  have h5 := near_row_same h hr (v := 5) (by norm_num)
  have h8 := near_row_same h hr (v := 8) (by norm_num)
  unfold rowPos at h5 h8
  simp only [StepOn.rowFar, StepOn.beyond, h5, h8,
    rowRest_same h hr V q, rowStat_same h hr V q]

end SigmaModel.ExpWeightSplit
