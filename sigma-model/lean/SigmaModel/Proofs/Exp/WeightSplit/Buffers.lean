module

public import SigmaModel.Proofs.Exp.Marginals.Covariance

/-!
# Separation of retained windows for WeightSplit (L1471, L1501–L1505)

A mark of a disjoint selection cannot change a local distance test inside another support.
The free-site sets therefore agree on the retained windows, and their cross covariances vanish.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

open Classical in
/-- A point close to a mark has its nearby block centres inside that mark's support. -/
theorem mem_support_of_near (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C : Finset (StepLabel G G')}
    {a : Lattice} {Y : G'} {t : ℝ} (ht : t ≤ 20)
    (hNear : X.Near (StepOn.patternOf C) t a)
    (hY : Close X.T a (X.g.blockPlace (X.T'.lift Y)) X.M) :
    Y ∈ supportUnion X.supp C := by
  obtain ⟨m, hm, hdist⟩ := hNear
  obtain ⟨l, hl, hmark, Z, hZ, hcentre⟩ := mark_centre X hg hc hm
  have hclose := (hcentre.symm.trans (Close.of_le hdist).symm).trans hY
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have htM : t * (X.M : ℝ) ≤ 20 * X.M :=
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
  refine Finset.mem_biUnion.mpr ⟨l, hl, ?_⟩
  rw [StepOn.supp, ite_eq_left hmark]
  exact mem_wide hg hc hZ (hclose.mono (by linarith))

open Classical in
/-- The distance tests of one selection are unchanged by adjoining a disjoint selection. -/
theorem near_union_iff (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {a : Lattice} {Y : G'} (hY : Y ∈ supportUnion X.supp C)
    (hclose : Close X.T a (X.g.blockPlace (X.T'.lift Y)) X.M)
    {t : ℝ} (ht : t ≤ 20) :
    X.Near (StepOn.patternOf (C ∪ D)) t a ↔ X.Near (StepOn.patternOf C) t a := by
  have habs : ¬ X.Near (StepOn.patternOf D) t a :=
    fun hn => Finset.disjoint_left.mp hdisj hY
      (mem_support_of_near X hg hc hM ht hn hclose)
  constructor
  · rintro ⟨m, hm, hd⟩
    obtain ⟨l, hl, hml⟩ := Finset.mem_biUnion.mp hm
    rcases Finset.mem_union.mp hl with hl | hl
    · exact ⟨m, Finset.mem_biUnion.mpr ⟨l, hl, hml⟩, hd⟩
    · exact (habs ⟨m, Finset.mem_biUnion.mpr ⟨l, hl, hml⟩, hd⟩).elim
  · rintro ⟨m, hm, hd⟩
    obtain ⟨l, hl, hml⟩ := Finset.mem_biUnion.mp hm
    exact ⟨m, Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_left _ hl, hml⟩, hd⟩

open Classical in
/-- The free-site membership in a component's support is independent of the remote pattern. -/
theorem free_union_iff (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {x : G} (hx : x ∈ X.sites (supportUnion X.supp C)) :
    x ∈ X.free (supportUnion X.supp C ∪ supportUnion X.supp D)
        (StepOn.patternOf (C ∪ D)) ↔
      x ∈ X.free (supportUnion X.supp C) (StepOn.patternOf C) := by
  have hY := (sites_mem X hg hc _ _).mp hx
  have hsite := (site_parent hg hc x).mono (by
    linarith [Nat.cast_nonneg (α := ℝ) X.g.side] : (X.g.side : ℝ) ≤ X.M)
  have hnear := near_union_iff X hg hc hM hdisj hY hsite (t := 3) (by norm_num)
  simp only [StepOn.free, Finset.mem_filter, hx,
    sites_mono X Finset.subset_union_left hx, hnear, true_and]

open Classical in
/-- The covariance agrees with the isolated selection on points with an interior window. -/
theorem cov_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {U : Finset G'} (hU : wide X.g X.T' X.M 1 U ⊆ supportUnion X.supp C)
    {x y : G} (hx : x ∈ X.sites U) (hy : y ∈ X.sites U) :
    X.covK (supportUnion X.supp C ∪ supportUnion X.supp D)
        (StepOn.patternOf (C ∪ D)) x y =
      X.covK (supportUnion X.supp C) (StepOn.patternOf C) x y := by
  let E := X.free (supportUnion X.supp C ∪ supportUnion X.supp D)
    (StepOn.patternOf (C ∪ D))
  let E' := X.free (supportUnion X.supp C) (StepOn.patternOf C)
  have he (z : G) (hz : X.T.dist z x ≤ X.range ∨ X.T.dist z y ≤ X.range) :
      z ∈ E ↔ z ∈ E' := by
    have hzs : z ∈ X.sites (supportUnion X.supp C) := by
      rcases hz with hz | hz
      · apply local_site X hg hc hM hU hx
        apply (site_close X.T hz).symm.mono
        linarith [range_le X, Nat.cast_nonneg (α := ℝ) X.M]
      · apply local_site X hg hc hM hU hy
        apply (site_close X.T hz).symm.mono
        linarith [range_le X, Nat.cast_nonneg (α := ℝ) X.M]
    exact free_union_iff X hg hc hM hdisj hzs
  have hw (p : G) (hp : ∀ z, X.T.dist z p ≤ X.range → (z ∈ E ↔ z ∈ E')) :
      window X.T.dist E X.range p = window X.T.dist E' X.range p := by
    ext z
    simp only [window, Finset.mem_filter]
    by_cases hz : X.T.dist z p ≤ X.range
    · simp [hz, hp z hz]
    · simp [hz]
  have hi (a b : G) (hab : window X.T.dist E X.range b = window X.T.dist E' X.range b) :
      windowInv X.prec X.T.dist E X.range 0 a b =
        windowInv X.prec X.T.dist E' X.range 0 a b := by
    let entry (W : Finset G) : ℝ := if hb : a ∈ W ∧ b ∈ W then
      (Matrix.of fun u v : W => X.prec u v + if u = v then (0 : ℝ) else 0)⁻¹
        ⟨a, hb.1⟩ ⟨b, hb.2⟩ else 0
    exact congrArg entry hab
  change windowCov X.prec X.T.dist E X.range 0 x y =
    windowCov X.prec X.T.dist E' X.range 0 x y
  unfold windowCov
  rw [hi x y (hw y fun z hz => he z (Or.inr hz)),
    hi y x (hw x fun z hz => he z (Or.inl hz))]

open Classical in
/-- A retained window cannot meet a different support, hence its cross covariance vanishes. -/
theorem cov_union_cross (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {U : Finset G'} (hU : wide X.g X.T' X.M 1 U ⊆ supportUnion X.supp C)
    {x y : G} (hx : x ∈ X.sites U) (hy : y ∈ X.sites (supportUnion X.supp D)) :
    X.covK (supportUnion X.supp C ∪ supportUnion X.supp D)
        (StepOn.patternOf (C ∪ D)) x y = 0 := by
  apply cov_far X
  intro hdist
  have hys : y ∈ X.sites (supportUnion X.supp C) := by
    apply local_site X hg hc hM hU hx
    exact (site_close X.T hdist).mono (by
      linarith [range_le X, Nat.cast_nonneg (α := ℝ) X.M])
  exact Finset.disjoint_left.mp hdisj ((sites_mem X hg hc _ _).mp hys)
    ((sites_mem X hg hc _ _).mp hy)

open Classical in
/-- Disjoint coarse supports also have disjoint sets of fine sites. -/
theorem sites_disjoint (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {S B : Finset G'} (hdisj : Disjoint S B) :
    Disjoint (X.sites S) (X.sites B) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact Finset.disjoint_left.mp hdisj
    ((sites_mem X hg hc _ _).mp hx) ((sites_mem X hg hc _ _).mp hy)

open Classical in
/-- Fixed-site sets split on disjoint support unions. -/
theorem fixed_union (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D)) :
    X.fixed (supportUnion X.supp C ∪ supportUnion X.supp D)
        (StepOn.patternOf (C ∪ D)) =
      X.fixed (supportUnion X.supp C) (StepOn.patternOf C) ∪
        X.fixed (supportUnion X.supp D) (StepOn.patternOf D) := by
  ext x
  let Y := X.T.blockOf X.g X.T' x
  have hsite := (site_parent hg hc x).mono (by
    linarith [Nat.cast_nonneg (α := ℝ) X.g.side] : (X.g.side : ℝ) ≤ X.M)
  simp only [StepOn.fixed, Finset.mem_filter, Finset.mem_union, sites_mem X hg hc]
  change (Y ∈ supportUnion X.supp C ∨ Y ∈ supportUnion X.supp D) ∧
      X.Near (StepOn.patternOf (C ∪ D)) 3 (X.T.sitePlace x) ↔ _
  by_cases hC : Y ∈ supportUnion X.supp C
  · have hD : Y ∉ supportUnion X.supp D := Finset.disjoint_left.mp hdisj hC
    rw [near_union_iff X hg hc hM hdisj hC hsite (by norm_num)]
    simp [Y, hC, hD]
  · by_cases hD : Y ∈ supportUnion X.supp D
    · have hnear := near_union_iff X hg hc hM hdisj.symm hD hsite (t := 3) (by norm_num)
      rw [Finset.union_comm D C] at hnear
      rw [hnear]
      simp [Y, hC, hD]
    · simp [Y, hC, hD]

open Classical in
/-- Auxiliary draw sets split on disjoint support unions. -/
theorem drawn_union (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D)) :
    X.drawn (supportUnion X.supp C ∪ supportUnion X.supp D)
        (StepOn.patternOf (C ∪ D)) =
      X.drawn (supportUnion X.supp C) (StepOn.patternOf C) ∪
        X.drawn (supportUnion X.supp D) (StepOn.patternOf D) := by
  ext Y
  have hclose : Close X.T (X.g.blockPlace (X.T'.lift Y))
      (X.g.blockPlace (X.T'.lift Y)) X.M := by
    exact ⟨0, map_zero _, by simp [euclNorm]⟩
  simp only [StepOn.drawn, Finset.mem_filter, Finset.mem_union]
  by_cases hC : Y ∈ supportUnion X.supp C
  · have hD : Y ∉ supportUnion X.supp D := Finset.disjoint_left.mp hdisj hC
    rw [near_union_iff X hg hc hM hdisj hC hclose (by norm_num)]
    simp [hC, hD]
  · by_cases hD : Y ∈ supportUnion X.supp D
    · have hnear := near_union_iff X hg hc hM hdisj.symm hD hclose
        (t := 14) (by norm_num)
      rw [Finset.union_comm D C] at hnear
      rw [hnear]
      simp [hC, hD]
    · simp [hC, hD]

end SigmaModel.ExpWeightSplit
