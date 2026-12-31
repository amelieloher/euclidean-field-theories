module

public import SigmaModel.Proofs.Loc.Difference.ComponentWeights
public import SigmaModel.Proofs.Loc.Difference.FootprintGeometry
public import SigmaModel.Proofs.Loc.Difference.TreeWeights
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# LocRegionDifference, footprint of a switching term (L2960–L2965)

The term's tree vertices give connected enlargements, and opposite copies
join along their common regions.
-/

public section

namespace SigmaModel.LocRegionDifference

open scoped BigOperators
open scoped Classical
noncomputable local instance (priority := high) regionDecidableEq (H : Type) :
    DecidableEq (Finset H) := Classical.decEq _

variable {G : Type} [AddCommGroup G] [Fintype G]

def vertexSites (v : LocTreeVertex G) : Finset G :=
  match v with
  | .inl R => R
  | .inr l => l.1.1

theorem connected_switch_enlargements (T : Periods G) (S : Finset (Finset G)) (a : Finset G)
    {π : Finset (Finset (Finset G)) × Finset (Finset (Finset G))}
    (hπ : π ∈ locSwitchComponents S a)
    (F : LocTreeVertex G → Finset G)
    (D : SwitchPart (Finset G) → Finset (LocTreeVertex G))
    (hF : ∀ v ∈ (switchParts π).biUnion D, vertexSites v ⊆ F v)
    (hconn : ∀ v ∈ (switchParts π).biUnion D, T.Connected (F v))
    (hreg : ∀ p ∈ switchParts π, locTreeRegions (D p) = p.2)
    (hne : ∀ p ∈ switchParts π, ∀ r ∈ p.2, r.Nonempty)
    (hD : ∀ p ∈ switchParts π, 0 < Bg.Polymer.spanningTreeCount
      ((SimpleGraph.fromRel (locTreeOverlap (G := G))).induce
        (D p : Set (LocTreeVertex G)))) :
    T.Connected (((switchParts π).biUnion D).biUnion F) := by
  rw [Finset.biUnion_biUnion]
  apply connected_biUnion_of_paths T (switchParts π) (fun p => (D p).biUnion F)
    (switchPartEdge (switchParts π))
  · intro p hp
    let adj v w := v ∈ D p ∧ w ∈ D p ∧ locTreeOverlap v w
    apply connected_biUnion_of_paths T (D p) F adj
      (fun v hv => hconn v (Finset.mem_biUnion.mpr ⟨p, hp, hv⟩))
    · rintro v w ⟨hv, hw, h⟩
      have hFv := hF v (Finset.mem_biUnion.mpr ⟨p, hp, hv⟩)
      have hFw := hF w (Finset.mem_biUnion.mpr ⟨p, hp, hw⟩)
      have he : (vertexSites v ∩ vertexSites w).Nonempty := by
        cases v <;> cases w <;> simp_all [vertexSites, locTreeOverlap, Finset.inter_comm]
      obtain ⟨x, hx⟩ := he
      exact ⟨x, hFv (Finset.mem_inter.mp hx).1, hFw (Finset.mem_inter.mp hx).2⟩
    · intro v hv w hw
      exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, h⟩) _ _
        (tree_has_paths _ (hD p hp) v hv w hw)
  · intro v w he
    obtain ⟨hv, hw, _, r, hr⟩ := he
    obtain ⟨hrv, hrw⟩ := Finset.mem_inter.mp hr
    have hrD : Sum.inl r ∈ D v := mem_treeRegions.mp (by rwa [hreg v hv])
    have hsD : Sum.inl r ∈ D w := mem_treeRegions.mp (by rwa [hreg w hw])
    obtain ⟨x, hx⟩ := hne v hv r hrv
    exact ⟨x, Finset.mem_biUnion.mpr ⟨_, hrD, hF _ (Finset.mem_biUnion.mpr ⟨v, hv, hrD⟩) hx⟩,
      Finset.mem_biUnion.mpr ⟨_, hsD, hF _ (Finset.mem_biUnion.mpr ⟨w, hw, hsD⟩) hx⟩⟩
  · intro v hv w hw
    have h := switch_component_paths hπ v hv w hw
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, h⟩) _ _ h

structure MarkedEnlargements (T : Periods G) (I : Finset (EdgeOf G)) (A : Finset (Finset G))
    (m : ℕ) (C : ℝ) where
  sites : Finset G → Finset G
  subset_sites : ∀ r ∈ A, r ⊆ sites r
  boundary_sites : ∀ r ∈ A, T.locBoundary r ⊆ (sites r : Set G)
  connected_sites : ∀ r ∈ A, T.Connected (sites r)
  card_sites : ∀ r ∈ A, ((sites r).card : ℝ) ≤ C * (m : ℝ) ^ 2 * (locMarksIn T I r).card
  marks_nonempty : ∀ r ∈ A, (locMarksIn T I r).Nonempty
  marks_inside : ∀ r ∈ A, ∀ e ∈ locMarksIn T I r, e.1 ∈ r ∧ T.tip e ∈ r
  disjoint_regions : (A : Set (Finset G)).PairwiseDisjoint id

omit [Fintype G] in
private theorem mark_mem {T : Periods G} {I : Finset (EdgeOf G)} {r : Finset G}
    {e : EdgeOf G} :
    e ∈ locMarksIn T I r ↔ e ∈ I ∧ (e.1 ∈ r ∨ T.tip e ∈ r) := by
  unfold locMarksIn
  exact Finset.mem_filter

theorem marked_enlargements (geometry : LocRegionGeometry.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H]
      (T : Periods H) (I : Finset (EdgeOf H)) (m : ℕ), 1 ≤ m →
      Nonempty (MarkedEnlargements T I (locRegions T I m) m C) := by
  obtain ⟨C, hC, hg⟩ := geometry
  refine ⟨9 * C, by positivity, ?_⟩
  intro G _ _ T I m hm
  let A := locRegions T I m
  obtain ⟨hreg, hsep, hboth⟩ := hg T I m hm
  have hdisj : (A : Set (Finset G)).PairwiseDisjoint id := by
    intro r hr t ht hrt
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h := hsep r hr t ht hrt x hx x hx'
    rw [ObsLoads.graphDist_self] at h
    omega
  have enlargement (r : ↥A) : ∃ Q : Finset G, (r : Finset G) ⊆ Q ∧
      T.locBoundary r ⊆ (Q : Set G) ∧ T.Connected Q ∧
      (Q.card : ℝ) ≤ (9 * C) * (m : ℝ) ^ 2 * (locMarksIn T I r).card := by
    obtain ⟨P, hP, hpconn, hsize⟩ := (hreg r r.property).2
    obtain ⟨Q, hQ, hbd, hQconn, hQsize⟩ := exists_boundary_enlargement T hP hpconn
    refine ⟨Q, hP.trans hQ, hbd, hQconn, ?_⟩
    calc
      _ ≤ 9 * (P.card : ℝ) := by exact_mod_cast hQsize
      _ ≤ 9 * (C * (m : ℝ) ^ 2 * (locMarksIn T I r).card) := by gcongr
      _ = _ := by ring
  choose Q hQ hbd hQconn hQsize using enlargement
  let sites (r : Finset G) := if hr : r ∈ A then Q ⟨r, hr⟩ else ∅
  refine ⟨⟨sites, ?_, ?_, ?_, ?_, fun r hr => (hreg r hr).1, ?_, hdisj⟩⟩
  · intro r hr
    dsimp only [sites]
    rw [dite_eq_left hr]
    exact hQ ⟨r, hr⟩
  · intro r hr
    dsimp only [sites]
    rw [dite_eq_left hr]
    exact hbd ⟨r, hr⟩
  · intro r hr
    dsimp only [sites]
    rw [dite_eq_left hr]
    exact hQconn ⟨r, hr⟩
  · intro r hr
    dsimp only [sites]
    rw [dite_eq_left hr]
    exact hQsize ⟨r, hr⟩
  · intro r hr e he
    obtain ⟨heI, her | her⟩ := mark_mem.mp he
    · obtain ⟨s, hs, hes, hts⟩ := hboth e heI
      have heq : r = s := not_not.mp fun h =>
        Finset.disjoint_left.mp (hdisj hr hs h) her hes
      simpa [heq] using And.intro hes hts
    · obtain ⟨s, hs, hes, hts⟩ := hboth e heI
      have heq : r = s := not_not.mp fun h =>
        Finset.disjoint_left.mp (hdisj hr hs h) her hts
      simpa [heq] using And.intro hes hts

omit [Fintype G] in
private theorem marks_card_le {T : Periods G} {I : Finset (EdgeOf G)} {A : Finset (Finset G)}
    {m : ℕ} {C : ℝ} (R : MarkedEnlargements T I A m C)
    {U : Finset (Finset G)} (hU : U ⊆ A) {Q : Finset G}
    (hQ : ∀ r ∈ U, r ⊆ Q) :
    ∑ r ∈ U, (locMarksIn T I r).card ≤ (locMarksIn T I Q).card := by
  have hdisj : (U : Set (Finset G)).PairwiseDisjoint (locMarksIn T I) := by
    intro r hr s hs hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact Finset.disjoint_left.mp (R.disjoint_regions (hU hr) (hU hs) hne)
      (R.marks_inside r (hU hr) e he).1 (R.marks_inside s (hU hs) e he').1
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨r, hr, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨heI, he'⟩ := mark_mem.mp he
  exact mark_mem.mpr ⟨heI, he'.imp (fun h => hQ r hr h) (fun h => hQ r hr h)⟩

omit [Fintype G] in
private theorem bound_region_card_sum {T : Periods G} {I : Finset (EdgeOf G)}
    {A : Finset (Finset G)} {m : ℕ} {C : ℝ} (hC : 0 ≤ C) (R : MarkedEnlargements T I A m C)
    {U : Finset (Finset G)} (hU : U ⊆ A) {Q : Finset G} (hQ : ∀ r ∈ U, r ⊆ Q) :
    (∑ r ∈ U, ((R.sites r).card : ℝ)) ≤ C * (m : ℝ) ^ 2 * (locMarksIn T I Q).card := by
  calc
    _ ≤ ∑ r ∈ U, C * (m : ℝ) ^ 2 * (locMarksIn T I r).card :=
      Finset.sum_le_sum fun r hr => R.card_sites r (hU hr)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      push_cast [← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast marks_card_le R hU hQ) (by positivity)

theorem switching_term_footprint (T : Periods G) (I : Finset (EdgeOf G))
    (A : Finset (Finset G)) {m M : ℕ} (hM : 1 ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (R : MarkedEnlargements T I A m C) (S : Finset (Finset G)) (a : Finset G)
    {π : Finset (Finset (Finset G)) × Finset (Finset (Finset G))}
    (hπ : π ∈ locSwitchComponents S a)
    (D : SwitchPart (Finset G) → Finset (LocTreeVertex G))
    (hreg : ∀ p ∈ switchParts π, locTreeRegions (D p) = p.2)
    (hsub : ∀ p ∈ switchParts π, D p ⊆ locTreeVertices A)
    (hD : ∀ p ∈ switchParts π, 0 < Bg.Polymer.spanningTreeCount
      ((SimpleGraph.fromRel (locTreeOverlap (G := G))).induce
        (D p : Set (LocTreeVertex G)))) :
    ∃ Q : Finset G, T.Connected Q ∧ a ⊆ Q ∧
      (∃ e ∈ I, e.1 ∈ a ∧ T.tip e ∈ a) ∧
      (∀ p ∈ switchParts π, locTreeReadout T A (D p) ⊆ (Q : Set G)) ∧
      (Q.card : ℝ) ≤ 50 * (M : ℝ) ^ 2 *
        (∑ p : ↥(switchParts π), (treeLabelLoad T M (D p) : ℝ)) +
          C * (m : ℝ) ^ 2 * (locMarksIn T I Q).card ∧
      (∑ p : ↥(switchParts π), (treeRegionSize (D p) : ℝ)) ≤
        2 * (C * (m : ℝ) ^ 2 * (locMarksIn T I Q).card) := by
  choose L hL _ hLconn hLcard using fun s : Finset G => load_connected_enlargement T hM s
  let W := switchParts π
  let V := W.biUnion D
  let F : LocTreeVertex G → Finset G :=
    fun v => match v with
      | .inl r => R.sites r
      | .inr l => L l.1.1
  let G₁ : LocTreeVertex G → Finset G :=
    fun v => match v with
      | .inl _ => ∅
      | .inr l => L l.1.1
  let U₀ := locTreeRegions V
  let Q₀ := V.biUnion F
  let U₁ := A.filter (fun r => ∃ l, Sum.inr l ∈ V ∧ (r ∩ l.1.1).Nonempty)
  let U := U₀ ∪ U₁
  let Q := Q₀ ∪ U₁.biUnion R.sites
  have hVA : V ⊆ locTreeVertices A := by
    intro v hv
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hv
    exact hsub p hp h
  have hUA : U ⊆ A :=
    Finset.union_subset (treeRegions_subset hVA) (Finset.filter_subset _ _)
  have hregions (r : Finset G) (hr : r ∈ U) : R.sites r ⊆ Q := by
    intro x hx
    rcases Finset.mem_union.mp hr with hr | hr
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨Sum.inl r, mem_treeRegions.mp hr, hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hx⟩)
  have hregQ (r : Finset G) (hr : r ∈ U) : r ⊆ Q :=
    (R.subset_sites r (hUA hr)).trans (hregions r hr)
  have hcontains : π.1.biUnion id ⊆ U₀ := by
    intro r hr
    obtain ⟨s, hs, hrs⟩ := Finset.mem_biUnion.mp hr
    have hp := (mem_switchParts π true s).mpr hs
    exact mem_treeRegions.mpr (Finset.mem_biUnion.mpr
      ⟨(true, s), hp, mem_treeRegions.mp (by rwa [hreg _ hp])⟩)
  have haU : a ∈ U := by
    obtain ⟨p, hp, ha⟩ := switch_component_root hπ
    have hv : Sum.inl a ∈ V := Finset.mem_biUnion.mpr
      ⟨p, hp, mem_treeRegions.mp (by rwa [hreg p hp])⟩
    exact Finset.mem_union_left _ (mem_treeRegions.mpr hv)
  have hQ₀ : T.Connected Q₀ := by
    have hsubset (v : LocTreeVertex G) (hv : v ∈ V) : vertexSites v ⊆ F v := by
      cases v with
      | inl r => exact R.subset_sites r (treeRegions_subset hVA (mem_treeRegions.mpr hv))
      | inr l => exact hL l.1.1
    have hconn (v : LocTreeVertex G) (hv : v ∈ V) : T.Connected (F v) := by
      cases v with
      | inl r => exact R.connected_sites r (treeRegions_subset hVA (mem_treeRegions.mpr hv))
      | inr l => exact hLconn l.1.1
    exact connected_switch_enlargements T S a hπ F D hsubset hconn hreg
      (fun p hp r hr => by
        rw [← hreg p hp] at hr
        obtain ⟨e, he⟩ := R.marks_nonempty r (treeRegions_subset (hsub p hp) hr)
        exact ⟨e.1, (R.marks_inside r (treeRegions_subset (hsub p hp) hr) e he).1⟩) hD
  have hQ : T.Connected Q := by
    apply connected_union_family T U₁ Q₀ R.sites hQ₀
    · exact fun r hr => R.connected_sites r (Finset.mem_filter.mp hr).1
    · intro r hr
      obtain ⟨hrA, l, hl, x, hx⟩ := Finset.mem_filter.mp hr
      obtain ⟨hxr, hxl⟩ := Finset.mem_inter.mp hx
      exact ⟨x, Finset.mem_biUnion.mpr ⟨Sum.inr l, hl, hL _ hxl⟩, R.subset_sites r hrA hxr⟩
  obtain ⟨e, he⟩ := R.marks_nonempty a (hUA haU)
  obtain ⟨he₁, he₂⟩ := R.marks_inside a (hUA haU) e he
  refine ⟨Q, hQ, hregQ a haU, ⟨e, (mark_mem.mp he).1, he₁, he₂⟩, ?_, ?_, ?_⟩
  · intro p hp x hx
    obtain ⟨v, hv, hx⟩ := hx
    have hvV : v ∈ V := Finset.mem_biUnion.mpr ⟨p, hp, hv⟩
    cases v with
    | inl r => exact hregQ r (Finset.mem_union_left _ (mem_treeRegions.mpr hvV)) hx
    | inr l =>
        rcases hx with hx | ⟨r, hr, hrl, hx⟩
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Sum.inr l, hvV, hL _ hx⟩)
        · exact hregions r (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hr, l, hvV, hrl⟩)) (R.boundary_sites r hr hx)
  · have hcov : Q ⊆ U.biUnion R.sites ∪ V.biUnion G₁ := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
        cases v with
        | inl r =>
            exact Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ (mem_treeRegions.mpr hv), hxv⟩)
        | inr l => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Sum.inr l, hv, hxv⟩)
      · obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ hr, hx⟩)
    have hlabel : (V.biUnion G₁).card ≤
        50 * M ^ 2 * ∑ p ∈ W, treeLabelLoad T M (D p) := by
      rw [show V.biUnion G₁ = W.biUnion (fun p => (D p).biUnion G₁) from
        Finset.biUnion_biUnion W D G₁, Finset.mul_sum]
      apply Finset.card_biUnion_le.trans
      refine Finset.sum_le_sum fun p _ => ?_
      apply Finset.card_biUnion_le.trans
      rw [treeLabelLoad, Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => by cases v <;> simp [G₁, hLcard]
    have hr := bound_region_card_sum hC R hUA hregQ
    have hQcard : Q.card ≤ (U.biUnion R.sites).card + (V.biUnion G₁).card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hcardR : ((U.biUnion R.sites).card : ℝ) ≤ ∑ r ∈ U, ((R.sites r).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le :
        (U.biUnion R.sites).card ≤ ∑ r ∈ U, (R.sites r).card)
    have h₁ := hcardR.trans hr
    have h₂ : ((V.biUnion G₁).card : ℝ) ≤
        50 * (M : ℝ) ^ 2 * ∑ p : ↥W, (treeLabelLoad T M (D p) : ℝ) := by
      rw [Finset.sum_coe_sort W (fun p => (treeLabelLoad T M (D p) : ℝ))]
      exact_mod_cast hlabel
    exact (by exact_mod_cast hQcard :
      (Q.card : ℝ) ≤ ((U.biUnion R.sites).card : ℝ) + (V.biUnion G₁).card).trans
        ((add_le_add h₁ h₂).trans_eq (add_comm _ _))
  · have hr := bound_region_card_sum hC R hUA hregQ
    have hh : (∑ r ∈ U, (r.card : ℝ)) ≤ ∑ r ∈ U, ((R.sites r).card : ℝ) :=
      Finset.sum_le_sum fun r hr => by
        exact_mod_cast (Finset.card_le_card (R.subset_sites r (hUA hr)))
    have hsum := switch_parts_region_sum_le hπ U
      (hcontains.trans Finset.subset_union_left) (fun r => (r.card : ℝ)) (fun _ => by positivity)
    have he (p : ↥W) :
        (treeRegionSize (D p) : ℝ) = ∑ r ∈ p.val.2, (r.card : ℝ) := by
      rw [treeRegionSize_eq, hreg p p.property, Nat.cast_sum]
    simp_rw [he]
    exact hsum.trans (mul_le_mul_of_nonneg_left (hh.trans hr) (by norm_num))

end SigmaModel.LocRegionDifference




