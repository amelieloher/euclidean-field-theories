module

public import SigmaModel.Proofs.Exp.WeightSplit.Buffers
public import SigmaModel.Proofs.Exp.Marginals.Rows

/-!
# Mean separation for WeightSplit (L1501–L1505)

The local affine rows, their source terms and the window covariance
are unchanged by the fixed sites and marks of a disjoint component.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

open Classical in
/-- A local affine row is unaffected by joining a disjoint support. -/
theorem affine_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {U : Finset G'} (hU : wide X.g X.T' X.M 1 U ⊆ supportUnion X.supp C)
    {x : G} (hx : x ∈ X.sites U)
    {h : RowOf G ⊕ G'} (hh : Close X.T (X.T.sitePlace x) (rowPos X h) (X.M / 8 : ℝ))
    (V : Config G' n) (q : Config G n) :
    (h ∈ X.rows (supportUnion X.supp C ∪ supportUnion X.supp D)
        (StepOn.patternOf (C ∪ D)) ↔ h ∈ X.rows (supportUnion X.supp C)
          (StepOn.patternOf C)) ∧
    X.affine ⟨supportUnion X.supp C ∪ supportUnion X.supp D,
        StepOn.patternOf (C ∪ D), V, q⟩ h =
      X.affine ⟨supportUnion X.supp C, StepOn.patternOf C, V, q⟩ h := by
  let S := supportUnion X.supp C
  let T := supportUnion X.supp D
  let B := S ∪ T
  let m := StepOn.patternOf C
  have hS : S ⊆ B := Finset.subset_union_left
  have hf := fixed_eq X hg hc hM hS
  have hrow := row_region_eq X hg hc hM hS hU hx hh m V q hf
  have hxS : x ∈ X.sites S := by
    apply local_site X hg hc hM hU hx
    exact ⟨0, map_zero _, by simp [euclNorm]; positivity⟩
  have hY := (sites_mem X hg hc _ _).mp hxS
  have hclose := (hh.symm.trans (site_parent hg hc x)).mono (by
    linarith [Nat.cast_nonneg (α := ℝ) X.g.side] :
      (X.M : ℝ) / 8 + X.g.side ≤ X.M)
  have hnear := near_union_iff X hg hc hM hdisj hY hclose (t := 5 / 2) (by norm_num)
  have hrows : h ∈ X.rows B (StepOn.patternOf (C ∪ D)) ↔ h ∈ X.rows B m := by
    simp only [StepOn.rows, Finset.mem_filter, m]
    rw [← show rowPos X h = rowPlace X.g X.T X.T' (Sum.map Prod.snd id h) from rfl,
      hnear]
  refine ⟨hrows.trans hrow.1, ?_⟩
  calc
    _ = X.affine ⟨B, m, V, q⟩ h := by
      unfold StepOn.affine
      rw [fixed_union X hg hc hM hdisj, hf]
      have hfd : Disjoint (X.fixed S m) (X.fixed T (StepOn.patternOf D)) := by
        exact (sites_disjoint X hg hc hdisj).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.sum_union hfd]
      have hz : ∀ z ∈ X.fixed T (StepOn.patternOf D), X.rowK h z = 0 := by
        intro z hz
        by_contra hn
        have hzs : z ∈ X.sites S := by
          apply local_site X hg hc hM hU hx
          exact (hh.trans (row_close X hg hc ha hn)).mono (by
            have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
            linarith [cut_le X, range_le X])
        exact Finset.disjoint_left.mp (sites_disjoint X hg hc hdisj)
          hzs (Finset.mem_filter.mp hz).1
      have hzero : (∑ z ∈ X.fixed T (StepOn.patternOf D),
          (X.rowK h z * X.cutA (X.turnSq V q z)) • X.coord V q z) = 0 := by
        apply Finset.sum_eq_zero
        intro z hz'
        rw [hz z hz', zero_mul, zero_smul]
      change X.phys B (X.parent V) V h +
          ((∑ z ∈ X.fixed S m, (X.rowK h z * X.cutA (X.turnSq V q z)) • X.coord V q z) +
          (∑ z ∈ X.fixed T (StepOn.patternOf D),
            (X.rowK h z * X.cutA (X.turnSq V q z)) • X.coord V q z)) =
        X.phys B (X.parent V) V h +
          ∑ z ∈ X.fixed S m, (X.rowK h z * X.cutA (X.turnSq V q z)) • X.coord V q z
      rw [hzero, add_zero]
    _ = _ := hrow.2

private noncomputable def source (B : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) (q : Config G n) (y : G) : Amb n :=
  ∑ h ∈ X.rows B m, X.rowK h y • X.affine ⟨B, m, V, q⟩ h

open Classical in
private theorem source_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {U : Finset G'} (hU : wide X.g X.T' X.M 1 U ⊆ supportUnion X.supp C)
    {x y : G} (hx : x ∈ X.sites U) (hy : X.T.dist x y ≤ X.range)
    (V : Config G' n) (q : Config G n) :
    source X (supportUnion X.supp C ∪ supportUnion X.supp D)
        (StepOn.patternOf (C ∪ D)) V q y =
      source X (supportUnion X.supp C) (StepOn.patternOf C) V q y := by
  let s := StepState.mk (supportUnion X.supp C ∪ supportUnion X.supp D)
    (StepOn.patternOf (C ∪ D)) V q
  let t := StepState.mk (supportUnion X.supp C) (StepOn.patternOf C) V q
  have hrow (r : RowOf G ⊕ G') (hr : X.rowK r y ≠ 0) :
      (r ∈ X.rows s.B s.m ↔ r ∈ X.rows t.B t.m) ∧ X.affine s r = X.affine t r := by
    apply affine_union_eq X hg hc ha hM hdisj hU hx
    exact ((site_close X.T hy).trans (row_close X hg hc ha hr).symm).mono (by
      have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
      linarith [cut_le X, range_le X])
  let F (a : StepState n G G') := (X.rows a.B a.m).filter (fun r => X.rowK r y ≠ 0)
  have hF : F s = F t := by
    ext r
    simp only [F, Finset.mem_filter]
    by_cases hr : X.rowK r y = 0
    · simp [hr]
    · simp [hr, (hrow r hr).1]
  have hsum (a : StepState n G G') :
      (∑ r ∈ X.rows a.B a.m, X.rowK r y • X.affine a r) =
        ∑ r ∈ F a, X.rowK r y • X.affine a r := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hnot
    have hz : X.rowK r y = 0 := by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨hr, hn⟩)
    simp [hz]
  change (∑ r ∈ X.rows s.B s.m, X.rowK r y • X.affine s r) =
    ∑ r ∈ X.rows t.B t.m, X.rowK r y • X.affine t r
  rw [hsum s, hsum t]
  exact Finset.sum_congr hF (fun r hr => by
    rw [(hrow r (Finset.mem_filter.mp hr).2).2])

private theorem mu_sum (s : StepState n G G') {x : G} (hx : x ∈ X.free s.B s.m) :
    X.mu s x =
      -tang (X.parent s.V x : Amb n) (∑ y ∈ X.free s.B s.m,
        X.covK s.B s.m x y • tang (X.parent s.V y : Amb n)
          (source X s.B s.m s.V s.q y)) := by
  classical
  rw [StepOn.mu, dite_eq_left hx, tangentMean]
  simp only [StepOn.matC, StepOn.matD]
  congr 2
  rw [← Finset.sum_coe_sort (X.free s.B s.m)
    (fun y => X.covK s.B s.m x y • tang (X.parent s.V y : Amb n)
      (source X s.B s.m s.V s.q y))]
  apply Finset.sum_congr rfl
  intro y _
  unfold source
  rw [← Finset.sum_coe_sort (X.rows s.B s.m)
    (fun r => X.rowK r y • X.affine s r)]

open Classical in
private theorem cov_eq_of_membership (s t : StepState n G G') (x y : G)
    (h : ∀ z, X.T.dist z x ≤ X.range ∨ X.T.dist z y ≤ X.range →
      (z ∈ X.free s.B s.m ↔ z ∈ X.free t.B t.m)) :
    X.covK s.B s.m x y = X.covK t.B t.m x y := by
  have hw (p : G) (hp : ∀ z, X.T.dist z p ≤ X.range →
      (z ∈ X.free s.B s.m ↔ z ∈ X.free t.B t.m)) :
      window X.T.dist (X.free s.B s.m) X.range p =
        window X.T.dist (X.free t.B t.m) X.range p := by
    ext z
    simp only [window, Finset.mem_filter]
    by_cases hz : X.T.dist z p ≤ X.range
    · simp [hz, hp z hz]
    · simp [hz]
  have hi (a b : G)
      (hab : window X.T.dist (X.free s.B s.m) X.range b =
        window X.T.dist (X.free t.B t.m) X.range b) :
      windowInv X.prec X.T.dist (X.free s.B s.m) X.range 0 a b =
        windowInv X.prec X.T.dist (X.free t.B t.m) X.range 0 a b := by
    let entry (W : Finset G) : ℝ := if hb : a ∈ W ∧ b ∈ W then
      (Matrix.of fun u v : W => X.prec u v + if u = v then (0 : ℝ) else 0)⁻¹
        ⟨a,hb.1⟩ ⟨b,hb.2⟩ else 0
    exact congrArg entry hab
  unfold StepOn.covK windowCov
  rw [hi x y (hw y fun z hz => h z (Or.inr hz)),
    hi y x (hw x fun z hz => h z (Or.inl hz))]

open Classical in
/-- The affine mean at every retained free site of one component is unchanged
when a disjoint component is adjoined. -/
theorem mu_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {U : Finset G'} (hU : wide X.g X.T' X.M 1 U ⊆ supportUnion X.supp C)
    {x : G} (hx : x ∈ X.sites U) (V : Config G' n) (q : Config G n) :
    X.mu ⟨supportUnion X.supp C ∪ supportUnion X.supp D,
      StepOn.patternOf (C ∪ D), V, q⟩ x =
      X.mu ⟨supportUnion X.supp C, StepOn.patternOf C, V, q⟩ x := by
  let s := StepState.mk (supportUnion X.supp C ∪ supportUnion X.supp D)
    (StepOn.patternOf (C ∪ D)) V q
  let t := StepState.mk (supportUnion X.supp C) (StepOn.patternOf C) V q
  have hfree (z : G) (hz : X.T.dist x z ≤ 2 * X.range) :
      z ∈ X.free s.B s.m ↔ z ∈ X.free t.B t.m := by
    apply free_union_iff X hg hc hM hdisj
    apply local_site X hg hc hM hU hx
    exact (site_close X.T hz).mono (by
      linarith [range_le X, Nat.cast_nonneg (α := ℝ) X.M])
  have hself : x ∈ X.free s.B s.m ↔ x ∈ X.free t.B t.m := by
    apply hfree
    have hd : X.T.dist x x ≤ 0 := by
      simpa [euclNorm] using ObsTorus.dist_le X.T (x := x) (y := x) (z := 0) (by simp)
    exact hd.trans (by positivity)
  change X.mu s x = X.mu t x
  by_cases hxS : x ∈ X.free s.B s.m
  · have hxT := hself.mp hxS
    let F (a : StepState n G G') (y : G) :=
      X.covK a.B a.m x y • tang (X.parent a.V y : Amb n) (source X a.B a.m a.V a.q y)
    let W (a : StepState n G G') :=
      (X.free a.B a.m).filter (fun y => X.T.dist x y ≤ X.range)
    have hW : W s = W t := by
      ext y
      simp only [W, Finset.mem_filter]
      by_cases hy : X.T.dist x y ≤ X.range
      · simp [hy, hfree y (by linarith [Nat.cast_nonneg (α := ℝ) X.range])]
      · simp [hy]
    have hsum (a : StepState n G G') :
        (∑ y ∈ X.free a.B a.m, F a y) = ∑ y ∈ W a, F a y := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hy hyn
      have hn : ¬ X.T.dist x y ≤ X.range :=
        fun h => hyn (Finset.mem_filter.mpr ⟨hy, h⟩)
      simp [F, cov_far X a.B a.m hn]
    rw [mu_sum X s hxS, mu_sum X t hxT]
    change -tang (X.parent V x : Amb n) (∑ y ∈ X.free s.B s.m, F s y) =
      -tang (X.parent V x : Amb n) (∑ y ∈ X.free t.B t.m, F t y)
    rw [hsum s, hsum t]
    congr 2
    refine Finset.sum_congr hW fun y hy => ?_
    have hyd : X.T.dist x y ≤ X.range := (Finset.mem_filter.mp hy).2
    have he := cov_eq_of_membership X s t x y (fun z hz => hfree z (by
      rcases hz with hz | hz
      · rw [ObsEnergy.dist_symm X.T x z]
        linarith [Nat.cast_nonneg (α := ℝ) X.range]
      · rw [ObsEnergy.dist_symm X.T z y] at hz
        linarith [ObsEnergy.dist_triangle X.T x y z]))
    change X.covK s.B s.m x y • tang (X.parent V y : Amb n)
        (source X s.B s.m V q y) =
      X.covK t.B t.m x y • tang (X.parent V y : Amb n) (source X t.B t.m V q y)
    rw [he, source_union_eq X hg hc ha hM hdisj hU hx hyd V q]
  · have hxT : x ∉ X.free t.B t.m := fun h => hxS (hself.mpr h)
    simp [StepOn.mu, hxS, hxT]

end SigmaModel.ExpWeightSplit
