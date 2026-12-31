module

public import SigmaModel.Proofs.Exp.WeightSplit.Buffers

/-!
# Elementary factors for WeightSplit (L1444–L1469, L1501–L1505)

The attachment cutoffs, old weights, profile differences and chart differences
agree when distant marks are added.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem planeBall_mono {c : Lattice} {r R : ℝ} (h : r ≤ R) :
    planeBall c r ⊆ planeBall c R := by
  classical
  intro x hx
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨?_, hd.trans h⟩
  rw [Finset.mem_Icc] at hm ⊢
  have hc : (⌈r⌉₊ : ℤ) ≤ ⌈R⌉₊ := by exact_mod_cast Nat.ceil_mono h
  exact ⟨fun i => by
    have hi := hm.1 i
    dsimp at hi ⊢
    omega, fun i => by
    have hi := hm.2 i
    dsimp at hi ⊢
    omega⟩

open Classical in
theorem wide_radius_mono {a b : ℝ} (hab : a ≤ b) (P : Finset G') :
    wide X.g X.T' X.M a P ⊆ wide X.g X.T' X.M b P := by
  intro Y hY
  obtain ⟨Z, hZ, hz⟩ := Finset.mem_biUnion.mp hY
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  refine Finset.mem_biUnion.mpr ⟨Z, hZ, Finset.mem_image.mpr ⟨w, ?_, rfl⟩⟩
  apply planeBall_mono _ hw
  gcongr

open Classical in
theorem place_subset_support (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (l : StepLabel G G') : X.place l ⊆ X.supp l := by
  intro Y hY
  unfold StepOn.supp
  apply mem_wide hg hc hY
  exact ⟨0, map_zero _, by
    simp [euclNorm]
    split <;> positivity⟩

open Classical in
theorem near_site_union_iff (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {x : G} (hx : X.T.blockOf X.g X.T' x ∈ supportUnion X.supp C)
    {t : ℝ} (ht : t ≤ 20) :
    X.Near (StepOn.patternOf (C ∪ D)) t (X.T.sitePlace x) ↔
      X.Near (StepOn.patternOf C) t (X.T.sitePlace x) :=
  near_union_iff X hg hc hM hdisj hx ((site_parent hg hc x).mono (by
    linarith [Nat.cast_nonneg (α := ℝ) X.g.side])) ht

open Classical in
/-- The free sites inspected by an attachment cutoff are the same in the joined pattern. -/
theorem att_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {l : StepLabel G G'} (hl : l ∈ C) (B : Finset G')
    (V : Config G' n) (q : Config G n) :
    X.att ⟨B, StepOn.patternOf (C ∪ D), V, q⟩ (X.place l) =
      X.att ⟨B, StepOn.patternOf C, V, q⟩ (X.place l) := by
  have hW : wide X.g X.T' X.M 10 (X.place l) ⊆ X.supp l := by
    unfold StepOn.supp
    apply wide_radius_mono X
    split <;> norm_num
  unfold StepOn.att
  congr 1
  ext x
  simp only [StepOn.free, Finset.mem_filter]
  by_cases hx : X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 (X.place l)
  · have hsite : X.T.blockOf X.g X.T' x ∈ supportUnion X.supp C :=
      Finset.mem_biUnion.mpr ⟨l, hl, hW hx⟩
    simp [hx, near_site_union_iff X hg hc hM hdisj hsite (t := 3) (by norm_num)]
  · simp [hx]

open Classical in
theorem chart_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {o : G'} (hl : StepLabel.chart o ∈ C) (B : Finset G')
    (V : Config G' n) (q : Config G n) :
    X.factor ⟨B, StepOn.patternOf (C ∪ D), V, q⟩ (.chart o) =
      X.factor ⟨B, StepOn.patternOf C, V, q⟩ (.chart o) := by
  have ho : o ∈ supportUnion X.supp C := Finset.mem_biUnion.mpr
    ⟨_, hl, place_subset_support X hg hc _ (by simp [StepOn.place])⟩
  simp only [StepOn.factor]
  congr 2
  apply Finset.prod_congr _ fun _ _ => rfl
  ext x
  simp only [StepOn.free, Finset.mem_filter]
  by_cases hx : X.T.blockOf X.g X.T' x = o
  · have hsite : X.T.blockOf X.g X.T' x ∈ supportUnion X.supp C := hx ▸ ho
    simp [hx, near_site_union_iff X hg hc hM hdisj hsite (t := 3) (by norm_num),
      near_site_union_iff X hg hc hM hdisj hsite (t := 14) (by norm_num)]
  · simp [hx]

open Classical in
theorem old_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {P : Finset G} {J : Finset (EdgeOf G)} (hl : StepLabel.old P J ∈ C)
    (B : Finset G') (V : Config G' n) (q : Config G n) :
    X.factor ⟨B, StepOn.patternOf (C ∪ D), V, q⟩ (.old P J) =
      X.factor ⟨B, StepOn.patternOf C, V, q⟩ (.old P J) := by
  simp only [StepOn.factor, att_union_eq X hg hc hM hdisj hl B V q]

open Classical in
theorem prof_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {a : EdgeOf G ⊕ G'} (hl : StepLabel.prof a ∈ C)
    (B : Finset G') (V : Config G' n) (q : Config G n) :
    X.factor ⟨B, StepOn.patternOf (C ∪ D), V, q⟩ (.prof a) =
      X.factor ⟨B, StepOn.patternOf C, V, q⟩ (.prof a) := by
  have hplace : ∃ Y ∈ X.place (.prof a),
      Close X.T (rowPlace X.g X.T X.T' a) (X.g.blockPlace (X.T'.lift Y)) X.M := by
    cases a with
    | inl e =>
      refine ⟨X.T.blockOf X.g X.T' e.1, by simp [StepOn.place], ?_⟩
      exact ((fine_base X.T e).trans (site_parent hg hc e.1)).mono (by
        have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
        linarith)
    | inr Y =>
      exact ⟨Y, by simp [StepOn.place], ⟨0, map_zero _, by
        simp [rowPlace, euclNorm]⟩⟩
  obtain ⟨Y, hY, hclose⟩ := hplace
  have hYs : Y ∈ supportUnion X.supp C :=
    Finset.mem_biUnion.mpr ⟨_, hl, place_subset_support X hg hc _ hY⟩
  have hn := near_union_iff X hg hc hM hdisj hYs hclose (t := 14) (by norm_num)
  simp only [StepOn.factor, StepOn.beyond, hn, att_union_eq X hg hc hM hdisj hl B V q]

open Classical in
private theorem graphMask_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    (E : Finset (EdgeOf G))
    (hE : ∀ e ∈ E, X.T.blockOf X.g X.T' e.1 ∈ supportUnion X.supp C)
    (B : Finset G') (V : Config G' n) (q : Config G n) :
    X.graphMask ⟨B, StepOn.patternOf (C ∪ D), V, q⟩ E =
      X.graphMask ⟨B, StepOn.patternOf C, V, q⟩ E := by
  have hnear (e : EdgeOf G) (he : e ∈ E) :
      X.Near (StepOn.patternOf (C ∪ D)) 14 (X.T.bondPlace e) ↔
        X.Near (StepOn.patternOf C) 14 (X.T.bondPlace e) := by
    apply near_union_iff X hg hc hM hdisj (hE e he) _ (by norm_num)
    exact ((fine_base X.T e).trans (site_parent hg hc e.1)).mono (by
      have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
      linarith)
  have htest : (∀ e ∈ E, ¬ X.Near (StepOn.patternOf (C ∪ D)) 14 (X.T.bondPlace e)) ↔
      ∀ e ∈ E, ¬ X.Near (StepOn.patternOf C) 14 (X.T.bondPlace e) := by
    exact ⟨fun h e he hn => h e he ((hnear e he).mpr hn),
      fun h e he hn => h e he ((hnear e he).mp hn)⟩
  simp only [StepOn.graphMask, htest]

open Classical in
private theorem term_placement (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {C : Finset (StepLabel G G')} {κ : TermKind} {o : G'} {P : Finset G'} {r : Fin 3}
    (hl : StepLabel.term κ o P r ∈ C) :
    insert o P ⊆ supportUnion X.supp C := by
  intro Y hY
  exact Finset.mem_biUnion.mpr
    ⟨_, hl, place_subset_support X hg hc _ (by simpa only [StepOn.place] using hY)⟩

open Classical in
theorem smooth_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {o : G'} {P : Finset G'} {r : Fin 3} (hl : StepLabel.term .smooth o P r ∈ C)
    (B : Finset G') (V : Config G' n) (q : Config G n) :
    X.smoothExp ⟨B, StepOn.patternOf (C ∪ D), V, q⟩ o P =
      X.smoothExp ⟨B, StepOn.patternOf C, V, q⟩ o P := by
  unfold StepOn.smoothExp
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro E hE
  have hread (e : EdgeOf G) (he : e ∈ E) :
      X.T.blockOf X.g X.T' e.1 ∈ supportUnion X.supp C := by
    have he' := Finset.mem_powerset.mp hE he
    have hx : e.1 ∈ X.sites P := (Finset.mem_product.mp (Finset.mem_filter.mp he').1).1
    exact term_placement X hg hc hl (Finset.mem_insert_of_mem
      ((sites_mem X hg hc P e.1).mp hx))
  rw [graphMask_union_eq X hg hc hM hdisj E hread B V q]

open Classical in
theorem poly_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g  X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {j : Fin 2} {o : G'} {P : Finset G'} {r : Fin 3}
    (hl : StepLabel.term (.poly j) o P r ∈ C)
    (B : Finset G') (V : Config G' n) (q : Config G n) :
    X.polyExp ⟨B, StepOn.patternOf (C ∪ D), V, q⟩ (j + 1) o P =
      X.polyExp ⟨B, StepOn.patternOf C, V, q⟩ (j + 1) o P := by
  unfold StepOn.polyExp
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply tsum_congr
  intro a
  split_ifs with hP
  · have hread (e : EdgeOf G) (he : e ∈ X.polyEdges a x) :
        X.T.blockOf X.g X.T' e.1 ∈ supportUnion X.supp C := by
      apply term_placement X hg hc hl
      apply Finset.mem_insert_of_mem
      rw [← hP]
      apply Finset.mem_image_of_mem
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)
    rw [graphMask_union_eq X hg hc hM hdisj (X.polyEdges a x) hread B V q]
  · rfl

end SigmaModel.ExpWeightSplit
