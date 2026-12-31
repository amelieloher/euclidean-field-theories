module

public import SigmaModel.Proofs.Exp.Region.Geometry

/-!
# Local read operations for RegionFree (L1471, L1501–L1505)

The regional restrictions preserve the elementary spin, profile and cutoff reads.
-/

public section

namespace SigmaModel.ExpRegion

open ExpMarginals Bg.Polymer
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- The common local data for the two states. -/
structure ReadContext (B : Finset G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (q q' : Config G n) : Prop where
  grid : X.g.IsLawful
  coarse : X.T.IsCoarse X.g X.T'
  scale : 100 * (X.g.side : ℝ) ≤ X.M
  region : supportUnion X.supp C ⊆ B
  avg : X.O.avg = X.g.avg
  localQ : ∀ x ∈ X.sites (readBlocks X C), q x = q' x

namespace ReadContext

variable {X} {B : Finset G'} {C : Finset (StepLabel G G')} {V : Config G' n}
  {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')

include h

theorem read_subset : U ⊆ S := read_subset_support X h.grid h.scale C

theorem read_site_subset : X.sites U ⊆ X.sites S := sites_mono X h.read_subset

theorem free_iff {x : G} (hx : x ∈ X.sites U) :
    x ∈ X.free B m ↔ x ∈ X.free S m := by
  classical
  have hs := h.read_site_subset hx
  simp [StepOn.free,hs,sites_mono X h.region hs]

theorem place_read {l : StepLabel G G'} (hl : l ∈ C) {o : G'} (ho : o ∈ X.place l) :
    o ∈ U := by
  apply core_block X h.grid h.coarse (core_of_place X hl ho)
  exact ⟨0,map_zero _,by simp [euclNorm]⟩

theorem site_read {l : StepLabel G G'} (hl : l ∈ C) {x : G}
    (hx : X.T.blockOf X.g X.T' x ∈ X.place l) : x ∈ X.sites U :=
  (sites_mem X h.grid h.coarse _ _).mpr (h.place_read hl hx)

theorem site_near {a : Lattice} (ha : Core X C a) {x : G}
    (hx : Close X.T a (X.T.sitePlace x) (X.M / 2 : ℝ)) : x ∈ X.sites U :=
  core_site X h.grid h.coarse h.scale ha hx

theorem block_near {a : Lattice} (ha : Core X C a) {Y : G'}
    (hY : Close X.T a (X.g.blockPlace (X.T'.lift Y)) X.M) : Y ∈ U :=
  core_block X h.grid h.coarse ha hY

theorem edge_read {a : Lattice} (ha : Core X C a) {e : EdgeOf G}
    (he : Close X.T a (X.T.bondPlace e) (X.M / 4 : ℝ)) : e ∈ X.edges U := by
  classical
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast h.grid.side_pos
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨h.site_near ha ((he.trans (fine_base X.T e)).mono (by linarith [h.scale])),
      Finset.mem_univ _⟩,
    h.site_near ha ((he.trans (fine_tip X.T e)).mono (by linarith [h.scale]))⟩

theorem coarse_edge_read {a : Lattice} (ha : Core X C a) {e : EdgeOf G'}
    (he : Close X.T a (coarsePos X e) (X.M / 4 : ℝ)) : e ∈ X.T'.bondsIn U := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨h.block_near ha ((he.trans (coarse_base (T := X.T) h.grid e)).mono
      (by linarith [h.scale])),Finset.mem_univ _⟩,
    h.block_near ha ((he.trans (coarse_tip h.grid h.coarse e)).mono
      (by linarith [h.scale]))⟩

theorem diff_eq {e : EdgeOf G} (he : e ∈ X.edges U) : X.T.diff q e = X.T.diff q' e := by
  classical
  have hm := Finset.mem_filter.mp he
  unfold Periods.diff
  rw [h.localQ e.1 (Finset.mem_product.mp hm.1).1,h.localQ _ hm.2]

theorem chosen_eq (A : G' → Option Lattice) {Y : G'} (hY : Y ∈ U)
    (hA : ∀ k, A Y = some k → k ∈ X.g.block) :
    X.chosen A q Y = X.chosen A q' Y := by
  classical
  have he (k : Lattice) (hk : k ∈ X.g.block) :
      q (X.T.siteOf X.g X.T' Y k) = q' (X.T.siteOf X.g X.T' Y k) :=
    h.localQ _ (Finset.mem_biUnion.mpr ⟨Y,hY,Finset.mem_image.mpr ⟨k,hk,rfl⟩⟩)
  unfold StepOn.chosen
  split
  next hh =>
    have hmean : X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)) =
        X.g.mean (fun k => (q' (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
      unfold StepGrid.mean
      apply Finset.sum_congr rfl
      intro k hk
      simp only [he k hk]
    rw [hmean]
  next k hh => rw [he k (hA k hh)]

theorem turn_eq {x : G} (hx : x ∈ X.sites U) :
    X.turnSq V q x = X.turnSq V q' x := by
  simp only [StepOn.turnSq,h.localQ x hx]

theorem coord_eq {x : G} (hx : x ∈ X.sites U) :
    X.coord V q x = X.coord V q' x := by
  simp only [StepOn.coord,h.localQ x hx]

theorem free_filter_eq {p : G → Prop} [DecidablePred p]
    (hp : ∀ x, p x → x ∈ X.sites U) :
    (X.free B m).filter p = (X.free S m).filter p := by
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hx,hp'⟩ => ⟨(h.free_iff (hp x hp')).mp hx,hp'⟩,
    fun ⟨hx,hp'⟩ => ⟨(h.free_iff (hp x hp')).mpr hx,hp'⟩⟩

theorem att_eq {l : StepLabel G G'} (hl : l ∈ C) :
    X.att sB (X.place l) = X.att sS (X.place l) := by
  classical
  have hp (x : G) (hx : X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 (X.place l)) :
      x ∈ X.sites U := (sites_mem X h.grid h.coarse _ _).mpr
    (att_read X h.grid h.scale hl hx)
  unfold StepOn.att
  refine Finset.prod_congr (h.free_filter_eq hp) fun x hx => ?_
  rw [h.turn_eq (hp x (Finset.mem_filter.mp hx).2)]

theorem near_site {x : G} (hx : X.Near m 20 (X.T.sitePlace x)) :
    x ∈ X.sites U := by
  apply h.site_near (core_of_mark X h.grid h.coarse h.scale hx)
  exact ⟨0,map_zero _,by simp [euclNorm]; positivity⟩

theorem near_block {Y : G'} (hY : X.Near m 20 (X.g.blockPlace (X.T'.lift Y))) :
    Y ∈ U := by
  apply h.block_near (core_of_mark X h.grid h.coarse h.scale hY)
  exact ⟨0,map_zero _,by simp [euclNorm]⟩

theorem fixed_read {x : G} (hx : x ∈ X.fixed B m) : x ∈ X.sites U := by
  classical
  apply h.near_site
  obtain ⟨k,hk,hd⟩ := (Finset.mem_filter.mp hx).2
  exact ⟨k,hk,hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.M])⟩

theorem fixed_same : X.fixed B m = X.fixed S m :=
  fixed_eq X h.grid h.coarse h.scale h.region

theorem affine_input_eq (D : Finset G') (hD : X.fixed D m = X.fixed B m)
    (r : RowOf G ⊕ G') :
    X.affine ⟨D,m,V,q⟩ r = X.affine ⟨D,m,V,q'⟩ r := by
  unfold StepOn.affine
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have hr := h.fixed_read (hD ▸ hx)
  rw [h.turn_eq hr,h.coord_eq hr]

theorem mean_eq {x : G} (hx : x ∈ X.sites U) :
    X.mu sB x = X.mu sS x := by
  have hr := mu_local X h.grid h.coarse h.avg h.scale h.region
    (read_buffer X h.grid h.scale C) hx m V q h.fixed_same
  rw [hr]
  classical
  unfold StepOn.mu
  split
  · congr 1
    funext r
    exact h.affine_input_eq S h.fixed_same.symm r
  · rfl

theorem cov_eq_read {x y : G} (hx : x ∈ X.sites U) (hy : y ∈ X.sites U) :
    X.covK B m x y = X.covK S m x y :=
  cov_local X h.grid h.coarse h.scale h.region
    (read_buffer X h.grid h.scale C) hx hy m

theorem factor_old {P : Finset G} {J : Finset (EdgeOf G)} {κ : ℝ}
    (hl : StepLabel.old P J ∈ C) (hK : X.K.IsRegular X.T X.M X.u 32 κ) :
    X.factor sB (.old P J) = X.factor sS (.old P J) := by
  classical
  have hP : ∀ x ∈ P, q x = q' x := by
    intro x hx
    apply h.localQ x
    apply h.site_read hl
    have hn : P ≠ ∅ := Finset.ne_empty_of_mem hx
    simp only [StepOn.place,ite_eq_right hn,blocksOf]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have he := hK.isLocal P J (x := q) (y := q') hP
  simp only [StepOn.factor,h.att_eq hl,he]

theorem factor_prof {a : EdgeOf G ⊕ G'} (hl : StepLabel.prof a ∈ C) :
    X.factor sB (.prof a) = X.factor sS (.prof a) := by
  classical
  have he : X.profile q V (X.chosen (fun _ => none) q) a =
      X.profile q' V (X.chosen (fun _ => none) q') a := by
    cases a with
    | inl e =>
      have h₁ := h.site_read hl (x := e.1) (by simp [StepOn.place])
      have h₂ := h.site_read hl (x := X.T.tip e) (by simp [StepOn.place])
      simp only [StepOn.profile,Sum.elim_inl,Periods.diff,h.localQ _ h₁,h.localQ _ h₂]
    | inr Y =>
      have hY := h.place_read hl (o := Y) (by simp [StepOn.place])
      simp only [StepOn.profile,Sum.elim_inr,h.chosen_eq (fun _ => none) hY (by simp)]
  simp only [StepOn.factor,h.att_eq hl,he]

theorem factor_chart {o : G'} (hl : StepLabel.chart o ∈ C) :
    X.factor sB (.chart o) = X.factor sS (.chart o) := by
  classical
  have hp (x : G) (hx : X.T.blockOf X.g X.T' x = o ∧
      ¬ X.Near m 14 (X.T.sitePlace x)) : x ∈ X.sites U := by
    apply h.site_read hl
    simp [StepOn.place,hx.1]
  have he := h.free_filter_eq hp
  simp only [StepOn.factor]
  congr 2
  exact Finset.prod_congr he fun x hx => by rw [h.turn_eq (hp x (Finset.mem_filter.mp hx).2)]

end ReadContext

end SigmaModel.ExpRegion
