module

public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Exp.ReferenceWindows.PrecisionSupport
public import SigmaModel.Proofs.Step.SmoothSinglesAgreement.Geometry

/-!
Common finite coarse and fine patches for TorusSelectionIntegral (L1471, L1505, L2112).
-/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open ObsLoads

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- A coarse support and its complete layer of fine sites. -/
structure CommonPatch (g : StepGrid) (T : Periods G) (U : Periods G')
    (P : Finset Lattice) (w : ℝ) : Prop where
  grid : g.IsLawful
  coarse : T.IsCoarse g U
  small : IsSmallSet w P
  long : U.Long w
  positive : 2 < w

variable {g : StepGrid} {T : Periods G} {U : Periods G'} {P : Finset Lattice} {w : ℝ}
    (h : CommonPatch g T U P w)

/-- The whole parent layer consists of exactly the sites whose parents belong to the patch. -/
theorem plane_sites_mem (hg : g.IsLawful) (x : Lattice) :
    x ∈ sitesOf g Periods.plane Periods.plane P ↔ g.index x ∈ P := by
  exact Tools.mem_sites_iff hg (by
    intro x
    change x = 0 ↔ ∃ Y, Y = 0 ∧ x = g.mat *ᵥ Y
    simp) P x

include h

theorem CommonPatch.coarse_inj : Set.InjOn U.proj (P : Set Lattice) :=
  U.proj_injOn_small (by linarith [h.positive]) h.long h.small

/-- Projection is injective even on the entire fine parent layer. -/
theorem CommonPatch.fine_inj :
    Set.InjOn T.proj (sitesOf g Periods.plane Periods.plane P : Set Lattice) := by
  intro x hx y hy he
  have hp : T.proj (x - y) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨z, hz, heq⟩ := (h.coarse _).mp hp
  have hxy : x = y + g.mat *ᵥ z := by rw [← heq]; abel
  have hi : g.index x = g.index y := h.coarse_inj
    ((plane_sites_mem h.grid x).mp hx) ((plane_sites_mem h.grid y).mp hy) (by
      rw [hxy, h.grid.index_add, map_add, hz, add_zero])
  rw [hxy, h.grid.index_add] at hi
  have : z = 0 := by simpa using hi
  simpa [this] using hxy

/-- Projection takes full fine block regions to full fine block regions. -/
theorem CommonPatch.sites_image :
    (sitesOf g Periods.plane Periods.plane P).image T.proj =
      sitesOf g T U (P.image U.proj) := by
  classical
  ext x
  rw [Tools.mem_sites_iff h.grid h.coarse]
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rw [Tools.blockOf_proj h.grid h.coarse]
    exact Finset.mem_image_of_mem _ ((plane_sites_mem h.grid a).mp ha)
  · intro hx
    obtain ⟨Y, hY, he⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, hsite⟩ := Tools.siteOf_parent h.grid h.coarse x
    let a := k + g.mat *ᵥ Y
    refine Finset.mem_image.mpr ⟨a, (plane_sites_mem h.grid a).mpr ?_, ?_⟩
    · rw [show g.index a = g.index k + Y from h.grid.index_add _ _,
        (ObsGrid.mem_block_iff_index h.grid _).mp hk, zero_add]
      exact hY
    · rw [← hsite, Periods.siteOf, ← he]
      have hp : T.proj (g.mat *ᵥ (U.lift (U.proj Y) - Y)) = 0 :=
        (h.coarse _).mpr ⟨_, by simp [U.proj_lift], rfl⟩
      rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hp
      simp [a, map_add, hp, add_comm]

omit h in
/-- A short displacement from a point in a small patch has a unique lift in that patch. -/
theorem near_coarse_eq {a b z : Lattice} (ha : a ∈ P) (hb : b ∈ P)
    (hs : IsSmallSet w P) (hw : 2 < w) (hU : U.Long w)
    (hz : euclNorm (z - a) ≤ 1) (hp : U.proj z = U.proj b) : z = b := by
  obtain ⟨c, hc⟩ := hs
  have ht := euclNorm_add_le (a - c) (-(b - c))
  rw [euclNorm_neg, show a - c + -(b - c) = a - b by abel] at ht
  have hd : euclNorm (a - b) ≤ w / 2 := by linarith [hc a ha, hc b hb]
  by_contra hn
  have hl := hU (z - b) (sub_ne_zero.mpr hn) (by rw [map_sub, hp, sub_self])
  have hp := euclNorm_add_le (z - a) (a - b)
  rw [sub_add_sub_cancel] at hp
  linarith

/-- The tip of a lifted internal fine bond is the lift of its projected tip. -/
theorem CommonPatch.fine_neighbour {a b : Lattice}
    (ha : a ∈ sitesOf g Periods.plane Periods.plane P)
    (hb : b ∈ sitesOf g Periods.plane Periods.plane P)
    (i : Fin 2) (he : T.proj (a + unitStep i) = T.proj b) :
    a + unitStep i = b := by
  have hi : U.proj (g.index (a + unitStep i)) = U.proj (g.index b) := by
    rw [← Tools.blockOf_proj h.grid h.coarse, he, Tools.blockOf_proj h.grid h.coarse]
  have he' := near_coarse_eq ((plane_sites_mem h.grid a).mp ha)
    ((plane_sites_mem h.grid b).mp hb) h.small h.positive h.long
    ((euclNorm_le_stepNorm _).trans (by exact_mod_cast h.grid.neighbour a i)) hi
  apply h.fine_inj ((plane_sites_mem h.grid _).mpr
    (he'.symm ▸ (plane_sites_mem h.grid b).mp hb)) hb he

/-- The graph on the complete fine layer of the patch projects bijectively. -/
theorem CommonPatch.edges_image :
    (Periods.plane.bondsIn (sitesOf g Periods.plane Periods.plane P)).image T.projEdge =
      T.bondsIn (sitesOf g T U (P.image U.proj)) := by
  rw [← h.sites_image]
  classical
  ext e
  simp only [Finset.mem_image, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨f, ⟨hf, ht⟩, rfl⟩
    exact ⟨⟨f.1, hf, rfl⟩, ⟨Periods.plane.tip f, ht, by
      simp [Periods.tip, Periods.step, Periods.plane, Periods.projEdge]⟩⟩
  · rintro ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩
    have he : T.proj (a + unitStep e.2) = T.proj b := by
      rw [map_add, hpa, hpb, Periods.tip, Periods.step]
    have hab := h.fine_neighbour ha hb e.2 he
    exact ⟨(a, e.2), ⟨ha, by simpa [Periods.tip, Periods.step, Periods.plane, hab]
      using hb⟩, Prod.ext hpa rfl⟩

/-- Diameter of the fine layer, with allowance for the offsets in its two endpoint blocks. -/
theorem CommonPatch.fine_diameter {x y : Lattice}
    (hx : x ∈ sitesOf g Periods.plane Periods.plane P)
    (hy : y ∈ sitesOf g Periods.plane Periods.plane P) :
    euclNorm (x - y) ≤ (g.side : ℝ) * (w / 2 + 4) := by
  obtain ⟨c, hc⟩ := h.small
  have hcx := hc (g.index x) ((plane_sites_mem h.grid x).mp hx)
  have hcy := hc (g.index y) ((plane_sites_mem h.grid y).mp hy)
  have ht := euclNorm_add_le (g.index x - c) (-(g.index y - c))
  rw [euclNorm_neg, show g.index x - c + -(g.index y - c) =
    g.index x - g.index y by abel] at ht
  have hd : euclNorm (g.index x - g.index y) ≤ w / 2 := by linarith
  have hx' := ObsEnergy.block_diameter h.grid
    ((ObsGrid.mem_block_iff_index h.grid _).mp
      (ExpReferenceWindows.offset_mem_block h.grid x))
  have hy' := ObsEnergy.block_diameter h.grid
    ((ObsGrid.mem_block_iff_index h.grid _).mp
      (ExpReferenceWindows.offset_mem_block h.grid y))
  have he : x - y = (x - g.mat *ᵥ g.index x) +
      g.mat *ᵥ (g.index x - g.index y) + -(y - g.mat *ᵥ g.index y) := by
    rw [Matrix.mulVec_sub]
    abel
  have h1 := euclNorm_add_le (x - g.mat *ᵥ g.index x)
    (g.mat *ᵥ (g.index x - g.index y))
  rw [ObsTorus.norm_mat h.grid] at h1
  have h2 := euclNorm_add_le ((x - g.mat *ᵥ g.index x) +
    g.mat *ᵥ (g.index x - g.index y)) (-(y - g.mat *ᵥ g.index y))
  rw [← he, euclNorm_neg] at h2
  have h3 := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) g.side)
  linarith

omit h in
/-- A bounded distance test transports when the radius plus the displacement is shorter than
every nonzero period. -/
theorem dist_test_iff (T : Periods G) {p r : ℝ} (hT : T.Long p)
    (x y : Lattice) (hsize : euclNorm (x - y) + r < p) :
    T.dist (T.proj x) (T.proj y) ≤ r ↔ Periods.plane.dist x y ≤ r := by
  rw [ExpReferenceWindows.plane_dist]
  constructor
  · intro h
    obtain ⟨z, hz, hd⟩ := ObsTorus.exists_shortest T (T.proj x) (T.proj y)
    have hp : T.proj (y - x) = T.proj z := by simp [hz]
    have hl := euclNorm_add_le z (x - y)
    have ht : z = y - x := ExpReferenceWindows.eq_of_proj_eq T hT hp.symm
      (by rw [show z - (y - x) = z + (x - y) by abel]; linarith)
    rw [ht] at hd
    exact hd.trans_le h
  · exact fun h => (ObsTorus.dist_sub_le T x y).trans (by
      rw [← neg_sub y x, euclNorm_neg]
      exact h)

omit h in
/-- The same distance test for doubled places. -/
theorem place_test_iff (T : Periods G) {p r : ℝ} (hT : T.Long p)
    (a b : Lattice) (hsize : placeDist a b + r < p) :
    T.placeDist a b ≤ r ↔ Periods.plane.placeDist a b ≤ r := by
  rw [Tools.placeDist_le_iff, Tools.placeDist_le_iff]
  constructor
  · rintro ⟨z, hz, hl⟩
    have he : z = 0 := by
      by_contra hn
      have ht := euclNorm_add_le (a - b + 2 • z) (-(a - b))
      rw [euclNorm_neg, show a - b + 2 • z + -(a - b) = 2 • z by abel,
        Tools.eucl_two] at ht
      have hp := hT z hn hz
      unfold placeDist at hsize
      linarith
    exact ⟨0, rfl, by simpa [he] using hl⟩
  · rintro ⟨z, hz, hl⟩
    change z = 0 at hz
    exact ⟨0, map_zero _, by simpa [hz] using hl⟩

end SigmaModel.TorusWeightsProof
