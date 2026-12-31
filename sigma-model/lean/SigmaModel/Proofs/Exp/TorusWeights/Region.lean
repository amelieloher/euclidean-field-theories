module

public import SigmaModel.Proofs.Exp.TorusWeights.Places
public import SigmaModel.Proofs.Exp.TorusWeights.Finite
public import SigmaModel.Proofs.Exp.TorusGeometry.Proof

/-! Regional index correspondences for TorusSelectionIntegral (L1471, L1505, L2112). -/

public section

open scoped Classical Matrix

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- Geometric data shared by the plane and the projected selection. -/
structure RegionLift (X : StepOn 𝕜 n G G') (Y : StepOn 𝕜 n Lattice Lattice)
    (C : Finset (StepLabel Lattice Lattice)) (w₀ w : ℝ) : Prop where
  folded : X.IsFolded Y w₀
  valid : Y.ValidSel C
  patch : CommonPatch X.g X.T X.T' (supportUnion Y.supp C) w
  margin : (X.g.side : ℝ) * (w / 2 - 4) > 50 * X.M

variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ} (h : RegionLift X Y C w₀ w)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)

include h

theorem RegionLift.geometry : TorusGeometry.FoldGeometry Y X :=
  ⟨h.folded.data, h.folded.plane.1, h.folded.plane.2, h.patch.grid, h.patch.coarse⟩

theorem RegionLift.supports :
    X.ValidSel (C.image f) ∧ Set.InjOn f C ∧
      (∀ l ∈ C, X.supp (f l) = (Y.supp l).image X.T'.proj ∧
        ∀ o ∈ P, X.anchor (f l) (X.T'.proj o) = Y.anchor l o) :=
  h.geometry.forward
    ⟨h.patch.grid, h.patch.coarse, w, h.patch.positive, h.patch.long, h.patch.small⟩
    h.valid (by intro _ hx; exact hx)

theorem RegionLift.region_image : P' = (P).image X.T'.proj :=
  TorusGeometry.supportUnion_image fun l hl => (h.supports.2.2 l hl).1

theorem RegionLift.sites_image : (Y.sites P).image X.T.proj = X.sites P' := by
  rw [h.region_image]
  change (sitesOf Y.g Y.T Y.T' P).image X.T.proj = _
  rw [h.geometry.grid_eq, h.folded.plane.1, h.folded.plane.2]
  exact h.patch.sites_image

theorem RegionLift.edges_image : (Y.edges P).image X.T.projEdge = X.edges P' := by
  rw [h.region_image]
  change (Y.T.bondsIn (sitesOf Y.g Y.T Y.T' P)).image X.T.projEdge = _
  rw [h.geometry.grid_eq, h.folded.plane.1, h.folded.plane.2]
  exact h.patch.edges_image

theorem RegionLift.fine_inj : Set.InjOn X.T.proj (Y.sites P : Set Lattice) := by
  change Set.InjOn X.T.proj (sitesOf Y.g Y.T Y.T' P : Set Lattice)
  rw [h.geometry.grid_eq, h.folded.plane.1, h.folded.plane.2]
  exact h.patch.fine_inj

/-- Every mark has its base parent in the support. -/
theorem RegionLift.mark_parent (k : Mark Lattice Lattice) (hk : k ∈ m) :
    markParent X.g k ∈ P := by
  simp only [StepOn.patternOf, Finset.mem_biUnion] at hk
  obtain ⟨l, hl, hk⟩ := hk
  have hp := (TorusGeometry.place_subset_support Y l).trans
    (TorusGeometry.supp_subset_union Y.supp hl)
  apply hp
  cases l <;> simp [StepLabel.marks] at hk
  case fineMark e b =>
    subst k
    simp [markParent, StepOn.place, h.folded.plane.1, h.folded.plane.2,
      h.geometry.grid_eq, Periods.blockOf, Periods.plane]
  case blockMark o =>
    subst k
    simp [markParent, StepOn.place]
  case outMark e =>
    subst k
    simp [markParent, StepOn.place]

theorem RegionLift.parent_mem {x : Lattice} (hx : x ∈ Y.sites P) :
    X.g.index x ∈ P := by
  change x ∈ sitesOf Y.g Y.T Y.T' P at hx
  rw [h.geometry.grid_eq, h.folded.plane.1, h.folded.plane.2] at hx
  exact (plane_sites_mem h.patch.grid x).mp hx

/-- Transport of all site-based mark-distance tests in the patch. -/
theorem RegionLift.near_site {x : Lattice} (hx : x ∈ Y.sites P)
    {t : ℝ} (ht : t ≤ 50) :
    X.Near m' t (X.T.sitePlace (X.T.proj x)) ↔ Y.Near m t (Y.T.sitePlace x) := by
  have hsite : placeDist (2 • x) (X.g.blockPlace (X.g.index x)) ≤ 2 * X.g.side := by
    rw [← plane_place_eq]
    have hh := Tools.place_near_parent h.patch.grid Periods.plane Periods.plane
      (plane_coarse X.g) x
    change Periods.plane.placeDist (2 • x) (X.g.blockPlace (X.g.index x)) ≤ X.g.side at hh
    exact hh.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
  have hs : (X.g.side : ℝ) * (w / 2 - 4) > t * X.M :=
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans_lt h.margin
  unfold StepOn.Near
  rw [h.geometry.grid_eq, h.geometry.M_eq, h.folded.plane.1, h.folded.plane.2,
    pattern_image]
  have hh := h.patch.near_iff m h.mark_parent (h.parent_mem hx) hsite hs
  change IsNear X.g X.T X.T' ((m).image (projMark X.T X.T')) (t * X.M)
      (X.T.sitePlace (X.T.proj x)) ↔
      IsNear X.g Periods.plane Periods.plane m (t * X.M) (2 • x)
  rw [← hh]
  unfold IsNear
  simp only [Tools.site_place_project]

/-- Fixed spins are indexed by the same sites in the two regions. -/
theorem RegionLift.fixed_image :
    (Y.fixed P m).image X.T.proj = X.fixed P' m' := by
  unfold StepOn.fixed
  rw [← h.sites_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (h.near_site ha (by norm_num)).mpr hn⟩
  · rintro ⟨⟨a, ha, rfl⟩, hn⟩
    exact ⟨a, ⟨ha, (h.near_site ha (by norm_num)).mp hn⟩, rfl⟩

/-- Free Gaussian coordinates are indexed by the same sites in the two regions. -/
theorem RegionLift.free_image :
    (Y.free P m).image X.T.proj = X.free P' m' := by
  unfold StepOn.free
  rw [← h.sites_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, fun ht => hn ((h.near_site ha (by norm_num)).mp ht)⟩
  · rintro ⟨⟨a, ha, rfl⟩, hn⟩
    exact ⟨a, ⟨ha, fun ht => hn ((h.near_site ha (by norm_num)).mpr ht)⟩, rfl⟩

/-- Transport of block-centre mark tests. -/
theorem RegionLift.near_block {o : Lattice} (ho : o ∈ P)
    {t : ℝ} (ht : t ≤ 50) :
    X.Near m' t (X.g.blockPlace (X.T'.lift (X.T'.proj o))) ↔
      Y.Near m t (Y.g.blockPlace (Y.T'.lift o)) := by
  have hsite : placeDist (X.g.blockPlace o) (X.g.blockPlace o) ≤ 2 * X.g.side := by
    rw [← plane_place_eq, Tools.placeDist_self]
    positivity
  have hs : (X.g.side : ℝ) * (w / 2 - 4) > t * X.M :=
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans_lt h.margin
  unfold StepOn.Near
  rw [h.geometry.grid_eq, h.geometry.M_eq, h.folded.plane.1, h.folded.plane.2,
    pattern_image]
  change IsNear X.g X.T X.T' ((m).image (projMark X.T X.T')) (t * X.M)
      (X.g.blockPlace (X.T'.lift (X.T'.proj o))) ↔
      IsNear X.g Periods.plane Periods.plane m (t * X.M) (X.g.blockPlace o)
  rw [← h.patch.near_iff m h.mark_parent ho hsite hs]
  unfold IsNear
  simp only [Tools.block_place_project h.patch.coarse]

/-- Auxiliary draw indices agree under projection. -/
theorem RegionLift.drawn_image :
    (Y.drawn P m).image X.T'.proj = X.drawn P' m' := by
  unfold StepOn.drawn
  rw [h.region_image]
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (h.near_block ha (by norm_num)).mpr hn⟩
  · rintro ⟨⟨a, ha, rfl⟩, hn⟩
    exact ⟨a, ⟨ha, (h.near_block ha (by norm_num)).mp hn⟩, rfl⟩

/-- Transport of fine-bond midpoint tests. -/
theorem RegionLift.near_bond {e : EdgeOf Lattice} (he : e.1 ∈ Y.sites P)
    {t : ℝ} (ht : t ≤ 50) :
    X.Near m' t (X.T.bondPlace (X.T.projEdge e)) ↔ Y.Near m t (Y.T.bondPlace e) := by
  have hb : placeDist (edgePlace e) (X.g.blockPlace (X.g.index e.1)) ≤ 2 * X.g.side :=
    mark_near_parent h.patch.grid (Sum.inl e)
  have hs : (X.g.side : ℝ) * (w / 2 - 4) > t * X.M :=
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans_lt h.margin
  unfold StepOn.Near
  rw [h.geometry.grid_eq, h.geometry.M_eq, h.folded.plane.1, h.folded.plane.2,
    pattern_image]
  change IsNear X.g X.T X.T' ((m).image (projMark X.T X.T')) (t * X.M)
    (X.T.bondPlace (X.T.projEdge e)) ↔
    IsNear X.g Periods.plane Periods.plane m (t * X.M) (edgePlace e)
  rw [← h.patch.near_iff m h.mark_parent (h.parent_mem he) hb hs]
  unfold IsNear
  simp only [Periods.projEdge, Tools.bond_place_project]

/-- Transport of coarse-bond midpoint tests. -/
theorem RegionLift.near_coarse_bond {e : EdgeOf Lattice} (he : e.1 ∈ P)
    {t : ℝ} (ht : t ≤ 50) :
    X.Near m' t (X.g.coarsePlace (X.T'.lift (X.T'.proj e.1), e.2)) ↔
      Y.Near m t (Y.g.coarsePlace (Y.T'.lift e.1, e.2)) := by
  have hb : placeDist (X.g.coarsePlace e) (X.g.blockPlace e.1) ≤ 2 * X.g.side :=
    mark_near_parent h.patch.grid (Sum.inr (Sum.inr e))
  have hs : (X.g.side : ℝ) * (w / 2 - 4) > t * X.M :=
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans_lt h.margin
  unfold StepOn.Near
  rw [h.geometry.grid_eq, h.geometry.M_eq, h.folded.plane.1, h.folded.plane.2,
    pattern_image]
  change IsNear X.g X.T X.T' ((m).image (projMark X.T X.T')) (t * X.M)
    (X.g.coarsePlace (X.T'.lift (X.T'.proj e.1), e.2)) ↔
      IsNear X.g Periods.plane Periods.plane m (t * X.M) (X.g.coarsePlace e)
  rw [← h.patch.near_iff m h.mark_parent he hb hs]
  unfold IsNear
  simp only [Tools.coarse_place_project h.patch.coarse]

omit h in
/-- Projection of selected affine rows. -/
@[expose] def projRow (T : Periods G) (U : Periods G') :
    RowOf Lattice ⊕ Lattice → RowOf G ⊕ G' :=
  Sum.map (Prod.map id T.projEdge) U.proj

omit h in
theorem mem_rows_fine {H H' : Type} [AddCommGroup H] [AddCommGroup H']
    (Z : StepOn 𝕜 n H H') (B : Finset H') (μ : Finset (Mark H H')) (r : RowOf H) :
    Sum.inl r ∈ Z.rows B μ ↔ r.2 ∈ Z.edges B ∧
      ¬ Z.Near μ (5 / 2) (Z.T.bondPlace r.2) := by
  classical
  unfold StepOn.rows
  rw [Finset.mem_filter]
  simp [Finset.mem_disjSum, rowPlace]

omit h in
theorem mem_rows_block {H H' : Type} [AddCommGroup H] [AddCommGroup H']
    (Z : StepOn 𝕜 n H H') (B : Finset H') (μ : Finset (Mark H H')) (o : H') :
    Sum.inr o ∈ Z.rows B μ ↔ o ∈ B ∧
      ¬ Z.Near μ (5 / 2) (Z.g.blockPlace (Z.T'.lift o)) := by
  classical
  unfold StepOn.rows
  rw [Finset.mem_filter]
  simp [Finset.mem_disjSum, rowPlace]

/-- The selected affine rows project to the selected rows in the common region. -/
theorem RegionLift.rows_image :
    (Y.rows P m).image (projRow X.T X.T') = X.rows P' m' := by
  ext r
  constructor
  · intro hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    cases s with
    | inl s =>
      obtain ⟨hb, hn⟩ := (mem_rows_fine Y P m s).mp hs
      have he : s.2.1 ∈ Y.sites P := by
        have hh := hb
        simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true] at hh
        exact hh.1
      apply (mem_rows_fine X P' m' (s.1, X.T.projEdge s.2)).mpr
      exact ⟨h.edges_image ▸ Finset.mem_image_of_mem _ hb,
        fun ht => hn ((h.near_bond he (by norm_num)).mp ht)⟩
    | inr s =>
      obtain ⟨hb, hn⟩ := (mem_rows_block Y P m s).mp hs
      apply (mem_rows_block X P' m' (X.T'.proj s)).mpr
      exact ⟨h.region_image.symm ▸ Finset.mem_image_of_mem _ hb,
        fun ht => hn ((h.near_block hb (by norm_num)).mp ht)⟩
  · intro hr
    cases r with
    | inl r =>
      obtain ⟨hb, hn⟩ := (mem_rows_fine X P' m' r).mp hr
      obtain ⟨e, he, hproj⟩ := Finset.mem_image.mp (h.edges_image.symm ▸ hb)
      have he' : e.1 ∈ Y.sites P := by
        have hh := he
        simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true] at hh
        exact hh.1
      refine Finset.mem_image.mpr ⟨Sum.inl (r.1, e),
        (mem_rows_fine Y P m (r.1, e)).mpr ⟨he, ?_⟩, ?_⟩
      · intro ht
        exact hn (hproj ▸ (h.near_bond he' (by norm_num)).mpr ht)
      · simp [projRow, hproj]
    | inr o =>
      obtain ⟨hb, hn⟩ := (mem_rows_block X P' m' o).mp hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (h.region_image ▸ hb)
      exact Finset.mem_image.mpr ⟨Sum.inr a, (mem_rows_block Y P m a).mpr
        ⟨ha, fun ht => hn ((h.near_block ha (by norm_num)).mpr ht)⟩, rfl⟩

/-- The induced bijection on blocks of the two regions. -/
@[expose] noncomputable def RegionLift.blocksEquiv : P ≃ P' :=
  finsetImageEquiv _ _ X.T'.proj h.region_image.symm h.patch.coarse_inj

/-- The induced bijection on fixed sites of the two regions. -/
@[expose] noncomputable def RegionLift.fixedEquiv : Y.fixed P m ≃ X.fixed P' m' :=
  finsetImageEquiv _ _ X.T.proj h.fixed_image fun x hx y hy he => by
    simp only [StepOn.fixed, Finset.mem_coe, Finset.mem_filter] at hx hy
    exact h.fine_inj hx.1 hy.1 he

/-- The induced bijection on free sites of the two regions. -/
@[expose] noncomputable def RegionLift.freeEquiv : Y.free P m ≃ X.free P' m' :=
  finsetImageEquiv _ _ X.T.proj h.free_image fun x hx y hy he => by
    simp only [StepOn.free, Finset.mem_coe, Finset.mem_filter] at hx hy
    exact h.fine_inj hx.1 hy.1 he

/-- The induced bijection on auxiliary-draw sites of the two regions. -/
@[expose] noncomputable def RegionLift.drawnEquiv : Y.drawn P m ≃ X.drawn P' m' :=
  finsetImageEquiv _ _ X.T'.proj h.drawn_image fun x hx y hy he => by
    simp only [StepOn.drawn, Finset.mem_coe, Finset.mem_filter] at hx hy
    exact h.patch.coarse_inj hx.1 hy.1 he

/-- The induced bijection on fine bonds of the two regions. -/
@[expose] noncomputable def RegionLift.edgesEquiv : Y.edges P ≃ X.edges P' :=
  finsetImageEquiv _ _ X.T.projEdge (by convert h.edges_image) fun x hx y hy he => by
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true] at hx hy
    exact Prod.ext (h.fine_inj hx.1 hy.1 (congrArg Prod.fst he))
      (congrArg (fun e : EdgeOf G => e.2) he)

/-- Internal coarse bonds transport along the block bijection. -/
theorem RegionLift.coarse_edges_image :
    (Y.T'.bondsIn P).image X.T'.projEdge = X.T'.bondsIn P' := by
  rw [h.folded.plane.2, h.region_image]
  exact X.T'.bondsIn_image_small h.patch.positive h.patch.long h.patch.small

/-- The induced bijection on coarse bonds of the two regions. -/
@[expose] noncomputable def RegionLift.coarseEdgesEquiv : Y.T'.bondsIn P ≃ X.T'.bondsIn P' :=
  finsetImageEquiv _ _ X.T'.projEdge (by convert h.coarse_edges_image) fun x hx y hy he => by
    simp only [Periods.bondsIn, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hx hy
    exact Prod.ext (h.patch.coarse_inj hx.1 hy.1 (congrArg Prod.fst he))
      (congrArg (fun e : EdgeOf G' => e.2) he)

/-- Projection is injective on the selected rows. -/
theorem RegionLift.rows_inj :
    Set.InjOn (projRow X.T X.T') (Y.rows P m : Set (RowOf Lattice ⊕ Lattice)) := by
  intro a ha b hb he
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have h₁ := (mem_rows_fine Y P m a).mp ha
      have h₂ := (mem_rows_fine Y P m b).mp hb
      have he' : a.1 = b.1 ∧ X.T.projEdge a.2 = X.T.projEdge b.2 := by
        have hh : Prod.map id X.T.projEdge a = Prod.map id X.T.projEdge b := by
          simpa [projRow] using he
        exact ⟨congrArg (fun r : RowOf G => r.1) hh, congrArg (fun r : RowOf G => r.2) hh⟩
      have hpair : (h.edgesEquiv ⟨a.2, h₁.1⟩ : EdgeOf G) =
          (h.edgesEquiv ⟨b.2, h₂.1⟩ : EdgeOf G) := he'.2
      have hab := congrArg Subtype.val (h.edgesEquiv.injective (Subtype.ext hpair))
      exact congrArg Sum.inl (Prod.ext he'.1 hab)
    | inr b => simp [projRow] at he
  | inr a =>
    cases b with
    | inl b => simp [projRow] at he
    | inr b =>
      exact congrArg Sum.inr (h.patch.coarse_inj ((mem_rows_block Y P m a).mp ha).1
        ((mem_rows_block Y P m b).mp hb).1 (by simpa [projRow] using he))

/-- The induced bijection on selected rows of the two regions. -/
@[expose] noncomputable def RegionLift.rowsEquiv : Y.rows P m ≃ X.rows P' m' :=
  finsetImageEquiv _ _ (projRow X.T X.T') (by convert h.rows_image) h.rows_inj

end SigmaModel.TorusWeightsProof

