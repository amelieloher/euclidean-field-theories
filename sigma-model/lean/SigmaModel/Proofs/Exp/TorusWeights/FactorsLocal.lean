module

public import SigmaModel.Proofs.Exp.TorusWeights.Affine
public import SigmaModel.Proofs.Exp.IntegralBase.Wide

/-! Optional local factors and graph cutoffs on a common lift (L1501, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))

include h

omit [AddCommGroup G] [AddCommGroup G'] h in
theorem place_sub {l : StepLabel Lattice Lattice} (hl : l ∈ C) :
    Y.place l ⊆ P :=
  (TorusGeometry.place_subset_support Y l).trans (TorusGeometry.supp_subset_union Y.supp hl)

theorem RegionLift.place_eq {l : StepLabel Lattice Lattice} (hl : l ∈ C) :
    X.place (f l) = (Y.place l).image X.T'.proj := by
  have ho := TorusGeometry.oldOK_of_valid h.valid hl
  have hf := TorusGeometry.fits_of_place ho (place_sub hl)
  exact TorusGeometry.place_map (h.geometry.project_incidence _ _) hf ho

omit [AddCommGroup G] [AddCommGroup G'] h in
theorem wide10_sub {l : StepLabel Lattice Lattice} (hl : l ∈ C) :
    wide Y.g Y.T' Y.M 10 (Y.place l) ⊆ P := by
  have he : wide Y.g Y.T' Y.M 10 (Y.place l) ⊆ Y.supp l := by
    unfold StepOn.supp
    apply IntegralBase.wide_mono
    · split_ifs <;> norm_num
    · exact Finset.Subset.rfl
  exact he.trans (TorusGeometry.supp_subset_union Y.supp hl)

theorem RegionLift.wide10_eq {l : StepLabel Lattice Lattice} (hl : l ∈ C) :
    wide X.g X.T' X.M 10 (X.place (f l)) =
      (wide Y.g Y.T' Y.M 10 (Y.place l)).image X.T'.proj := by
  rw [h.place_eq hl, h.geometry.grid_eq, h.geometry.M_eq, h.folded.plane.2]
  exact TorusGeometry.wide_image _ _ _ _

theorem RegionLift.parent_index_eq (x : Lattice) :
    X.T.blockOf X.g X.T' (X.T.proj x) = X.T'.proj (Y.T.blockOf Y.g Y.T' x) := by
  rw [Tools.blockOf_proj h.patch.grid h.patch.coarse, h.folded.plane.1,
    h.folded.plane.2, h.geometry.grid_eq]
  rfl

theorem RegionLift.in_parent {x : Lattice} (hx : x ∈ Y.sites P) :
    Y.T.blockOf Y.g Y.T' x ∈ P := by
  rw [h.folded.plane.1, h.folded.plane.2, h.geometry.grid_eq]
  exact h.parent_mem hx

theorem RegionLift.cutB_eq : X.cutB = Y.cutB := by
  exact congrArg (fun D : StepData => fun t => Bg.descendingCutoff
    ((2 * D.Kc * D.u) ^ 2) ((3 * D.Kc * D.u) ^ 2) t) h.folded.data.symm

variable (V : Config G' n) (q : Config Lattice n) (q' : Config G n)
    (hq : SpinAgreement (X := X) (Y := Y) (C := C) q q')

local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

include hq

/-- The auxiliary product of second chart cutoffs is transported exactly. -/
theorem RegionLift.att_eq {l : StepLabel Lattice Lattice} (hl : l ∈ C) :
    X.att s' (X.place (f l)) = Y.att s (Y.place l) := by
  unfold StepOn.att
  dsimp only
  rw [h.wide10_eq hl]
  simp only [Finset.prod_filter]
  rw [← Finset.prod_attach (X.free P' m'), ← Finset.prod_attach (Y.free P m)]
  symm
  apply Fintype.prod_equiv h.freeEquiv
  intro x
  have hx := x.property
  simp only [StepOn.free, Finset.mem_filter] at hx
  have hp := h.in_parent hx.1
  have hm : X.T.blockOf X.g X.T' (X.T.proj x) ∈
      (wide Y.g Y.T' Y.M 10 (Y.place l)).image X.T'.proj ↔
      Y.T.blockOf Y.g Y.T' x ∈ wide Y.g Y.T' Y.M 10 (Y.place l) := by
    rw [h.parent_index_eq]
    constructor
    · intro hx'
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx'
      rwa [h.patch.coarse_inj (wide10_sub hl ha) hp he] at ha
    · exact Finset.mem_image_of_mem _
  have hm' : X.T.blockOf X.g X.T' (h.freeEquiv x) ∈
      (wide Y.g Y.T' Y.M 10 (Y.place l)).image X.T'.proj ↔
      Y.T.blockOf Y.g Y.T' x ∈ wide Y.g Y.T' Y.M 10 (Y.place l) := hm
  by_cases ht : Y.T.blockOf Y.g Y.T' x ∈ wide Y.g Y.T' Y.M 10 (Y.place l)
  · rw [ite_eq_left ht, ite_eq_left (hm'.mpr ht)]
    exact (congrFun h.cutB_eq _).symm.trans
      (congrArg X.cutB (h.turnSq_eq hq V hx.1)).symm
  · rw [ite_eq_right ht, ite_eq_right (mt hm'.mp ht)]

omit hq in
theorem RegionLift.mem_sites_iff (x : Lattice) :
    x ∈ Y.sites P ↔ Y.T.blockOf Y.g Y.T' x ∈ P := by
  have hcoarse : Y.T.IsCoarse Y.g Y.T' := by
    rw [h.folded.plane.1, h.folded.plane.2]
    exact plane_coarse Y.g
  exact Tools.step_mem_sites_iff Y (h.geometry.grid_eq.symm ▸ h.patch.grid) hcoarse P x

omit hq in
theorem RegionLift.profile_edge_mem {e : EdgeOf Lattice}
    (hl : StepLabel.prof (.inl e) ∈ C) : e ∈ Y.edges P := by
  have hp := place_sub (Y := Y) hl
  have h₁ : Y.T.blockOf Y.g Y.T' e.1 ∈ P := hp (by simp [StepOn.place])
  have h₂ : Y.T.blockOf Y.g Y.T' (Y.T.tip e) ∈ P := hp (by simp [StepOn.place])
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true]
  exact ⟨(h.mem_sites_iff e.1).mpr h₁, (h.mem_sites_iff _).mpr h₂⟩

/-- The unassigned profile factor at a fine bond agrees. -/
theorem RegionLift.profile_fine_eq {e : EdgeOf Lattice} (hl : StepLabel.prof (.inl e) ∈ C) :
    X.factor s' (f (.prof (.inl e))) = Y.factor s (.prof (.inl e)) := by
  have he := h.profile_edge_mem hl
  have hbase : e.1 ∈ Y.sites P := by
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at he
    exact he.1
  have ht := h.near_bond hbase (by norm_num : (14 : ℝ) ≤ 50)
  have hu : Y.u = X.u := congrArg StepData.u h.folded.data
  have hpr : X.profile q' V (X.chosen (fun _ => none) q') (.inl (X.T.projEdge e)) =
      Y.profile q (V₀ V) (Y.chosen (fun _ => none) q) (.inl e) := by
    simp only [StepOn.profile, Sum.elim_inl, h.diff_eq hq he, hu]
  change X.factor s' (.prof (.inl (X.T.projEdge e))) = _
  simp only [StepOn.factor]
  congr 1
  change X.beyond m' 14 (X.T.bondPlace (X.T.projEdge e))
      (X.att s' (X.place (f (.prof (.inl e)))) *
        (X.profile q' V (X.chosen (fun _ => none) q') (.inl (X.T.projEdge e)) - 1)) =
    Y.beyond m 14 (Y.T.bondPlace e) (Y.att s (Y.place (.prof (.inl e))) *
        (Y.profile q (V₀ V) (Y.chosen (fun _ => none) q) (.inl e) - 1))

  rw [h.att_eq V q q' hq hl, hpr]
  unfold StepOn.beyond
  simp [ht]

/-- The unassigned profile factor at a block agrees. -/
theorem RegionLift.profile_block_eq {o : Lattice} (hl : StepLabel.prof (.inr o) ∈ C) :
    X.factor s' (f (.prof (.inr o))) = Y.factor s (.prof (.inr o)) := by
  have ho : o ∈ P := place_sub (Y := Y) hl (by simp [StepOn.place])
  have ht := h.near_block ho (by norm_num : (14 : ℝ) ≤ 50)
  have hu : Y.u = X.u := congrArg StepData.u h.folded.data
  have hW : Y.W = X.W := congrArg StepData.W h.folded.data
  have hpr : X.profile q' V (X.chosen (fun _ => none) q') (.inr (X.T'.proj o)) =
      Y.profile q (V₀ V) (Y.chosen (fun _ => none) q) (.inr o) := by
    have hc := h.chosen_eq hq (A := fun _ => none) (A₀ := fun _ => none)
      ho rfl (by simp)
    simp only [StepOn.profile, Sum.elim_inr, hu, hW, hc]
  change X.factor s' (.prof (.inr (X.T'.proj o))) = _
  simp only [StepOn.factor]
  congr 1
  change X.beyond m' 14 (X.g.blockPlace (X.T'.lift (X.T'.proj o)))
      (X.att s' (X.place (f (.prof (.inr o)))) *
        (X.profile q' V (X.chosen (fun _ => none) q') (.inr (X.T'.proj o)) - 1)) =
    Y.beyond m 14 (Y.g.blockPlace (Y.T'.lift o)) (Y.att s (Y.place (.prof (.inr o))) *
        (Y.profile q (V₀ V) (Y.chosen (fun _ => none) q) (.inr o) - 1))

  rw [h.att_eq V q q' hq hl, hpr]
  unfold StepOn.beyond
  simp [ht]

/-- The unassigned chart cutoff at a block is preserved. -/
theorem RegionLift.chart_eq {o : Lattice} (hl : StepLabel.chart o ∈ C) :
    X.factor s' (f (.chart o)) = Y.factor s (.chart o) := by
  have ho : o ∈ P := place_sub (Y := Y) hl (by simp [StepOn.place])
  change X.factor s' (.chart (X.T'.proj o)) = _
  simp only [StepOn.factor]
  congr 2
  simp only [Finset.prod_filter]
  rw [← Finset.prod_attach (X.free P' m'), ← Finset.prod_attach (Y.free P m)]
  symm
  apply Fintype.prod_equiv h.freeEquiv
  intro x
  have hx := x.property
  simp only [StepOn.free, Finset.mem_filter] at hx
  have hp : X.T.blockOf X.g X.T' (h.freeEquiv x) = X.T'.proj o ↔
      Y.T.blockOf Y.g Y.T' x = o := by
    change X.T.blockOf X.g X.T' (X.T.proj x) = X.T'.proj o ↔ _
    rw [h.parent_index_eq]
    exact ⟨h.patch.coarse_inj (h.in_parent hx.1) ho, congrArg X.T'.proj⟩
  have hn : X.Near m' 14 (X.T.sitePlace (h.freeEquiv x)) ↔
      Y.Near m 14 (Y.T.sitePlace x) := h.near_site hx.1 (by norm_num)
  have he : (X.T.blockOf X.g X.T' (h.freeEquiv x) = X.T'.proj o ∧
      ¬ X.Near m' 14 (X.T.sitePlace (h.freeEquiv x))) ↔
      (Y.T.blockOf Y.g Y.T' x = o ∧ ¬ Y.Near m 14 (Y.T.sitePlace x)) :=
    and_congr hp (not_congr hn)
  by_cases ht : Y.T.blockOf Y.g Y.T' x = o ∧ ¬ Y.Near m 14 (Y.T.sitePlace x)
  · rw [ite_eq_left ht, ite_eq_left (he.mpr ht)]
    exact (congrFun h.cutA_eq _).symm.trans
      (congrArg X.cutA (h.turnSq_eq hq V hx.1)).symm
  · rw [ite_eq_right ht, ite_eq_right (mt he.mp ht)]

/-- Every internal graph mask transports under the internal edge projection. -/
theorem RegionLift.graphMask_eq (E : Finset (EdgeOf Lattice)) (hE : E ⊆ Y.edges P) :
    X.graphMask s' (E.image X.T.projEdge) = Y.graphMask s E := by
  classical
  have hbase (e : EdgeOf Lattice) (he : e ∈ E) : e.1 ∈ Y.sites P := by
    have hh := hE he
    simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hh
    exact hh.1
  have hnear : (∀ e ∈ E.image X.T.projEdge, ¬ X.Near m' 14 (X.T.bondPlace e)) ↔
      ∀ e ∈ E, ¬ Y.Near m 14 (Y.T.bondPlace e) := by
    constructor
    · intro hn e he hm
      exact hn _ (Finset.mem_image_of_mem _ he)
        ((h.near_bond (hbase e he) (by norm_num)).mpr hm)
    · intro hn e he hm
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact hn _ ha ((h.near_bond (hbase a ha) (by norm_num)).mp hm)
  have hu : Y.u = X.u := congrArg StepData.u h.folded.data
  have hshort : X.T.Short X.u (E.image X.T.projEdge) q' ↔ Y.T.Short Y.u E q := by
    unfold Periods.Short
    constructor
    · intro hn e he
      simpa only [h.diff_eq hq (hE he), hu] using hn _ (Finset.mem_image_of_mem _ he)
    · intro hn e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      simpa only [h.diff_eq hq (hE ha), hu] using hn a ha
  have hi : Set.InjOn X.T.projEdge (E : Set (EdgeOf Lattice)) := by
    intro a ha b hb he
    exact Prod.ext (h.fine_inj (hbase a ha) (hbase b hb) (congrArg Prod.fst he))
      (congrArg (fun a : EdgeOf G => a.2) he)
  unfold StepOn.graphMask
  dsimp only
  by_cases ht : ∀ e ∈ E, ¬ Y.Near m 14 (Y.T.bondPlace e)
  · rw [ite_eq_left ht, ite_eq_left (hnear.mpr ht), Finset.prod_image hi]
    exact Finset.prod_congr rfl fun e he => by rw [h.diff_eq hq (hE he), hu]
  · rw [ite_eq_right ht, ite_eq_right (mt hnear.mp ht)]
    exact if_congr hshort rfl rfl

end SigmaModel.TorusWeightsProof


