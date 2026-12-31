module

public import Phi44.Statements.Foundations.Fnd.GPPS.Magnetisation
public import Phi44.Proofs.Foundations.GPPS.Perc.Events
public import Phi44.Proofs.Foundations.GPPS.Cluster.Boxes
import all Phi44.Proofs.Foundations.GPPS.Perc.Events
import Phi44.Proofs.Foundations.GPPS.Cluster.Labels

/-! # Local crossings and percolation in the mixed-current limit -/

open Filter MeasureTheory Set Relation
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSPerc Phi44.Proofs.GPPSCluster Phi44.Proofs.GPPSLimit

@[expose] public noncomputable def shellEscape (S : Finset Site) (s : ℕ) : Set (TangledPair Site) :=
  ⋃ x : S, ⋃ y : boxShell s, connectionIn (box (s + 1)) x y

@[expose] public noncomputable def escapeThrough (S : Finset Site) (b s : ℕ) : Set (TangledPair Site) :=
  ⋂ i : Fin (s + 1), shellEscape S (b + i)

private theorem escape_measurable (hm : current_events_measurable) (S : Finset Site) (s : ℕ) :
    MeasurableSet (shellEscape S s) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurable_connectionIn hm _ _ _

private theorem escapeThrough_antitone (S : Finset Site) (b : ℕ) : Antitone (escapeThrough S b) := by
  intro s t hst q hq
  exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mp hq ⟨i, by omega⟩

private theorem connection_controls (S : Finset Site) (x y : Site) {q w : TangledPair Site}
    (hc : ∀ a ∈ S, ∀ b ∈ S,
      q.1.1 s(some a, some b) = w.1.1 s(some a, some b) ∧
      q.1.2 s(some a, some b) = w.1.2 s(some a, some b))
    (ht : ∀ a ∈ S, q.2 a = w.2 a) :
    q ∈ connectionIn S x y ↔ w ∈ connectionIn S x y := by
  have he (a b : Site) (ha : a ∈ S) (hb : b ∈ S) (c : Bool) :
      (if c then q.1.2 else q.1.1) s(some a, some b) =
        (if c then w.1.2 else w.1.1) s(some a, some b) := by
    have hh := hc a ha b hb
    cases c
    · exact hh.1
    · exact hh.2
  have hv (u : ClusterVertex) (hu : u ∈ internalPorts S) :
      u ∈ (clusterGraph q).vertices ↔ u ∈ (clusterGraph w).vertices := by
    obtain ⟨a, ha, b, hb, c, i, rfl⟩ := internalPorts_form hu
    change IsGraphVertex univ false q 0 0 (some (a, (c, .inl (some b, i)))) ↔
      IsGraphVertex univ false w 0 0 (some (a, (c, .inl (some b, i))))
    simp only [IsGraphVertex, he a b ha hb c]
  have hl (a b : Site) (ha : a ∈ S) (hb : b ∈ S) (p r : ColouredPort Site) :
      portLink q a p b r ↔ portLink w a p b r := by
    simp only [portLink, ht a ha, he a b ha hb]
  have hadj (u v : ClusterVertex) (hu : u ∈ internalPorts S) (hv' : v ∈ internalPorts S) :
      ClusterAdj q u v ↔ ClusterAdj w u v := by
    obtain ⟨a, ha, _, _, _, _, rfl⟩ := internalPorts_form hu
    obtain ⟨b, hb, _, _, _, _, rfl⟩ := internalPorts_form hv'
    rw [cluster_adj_iff, cluster_adj_iff, hl a b ha hb, hl b a hb ha]
    exact and_congr (hv _ hu) (and_congr (hv _ hv') Iff.rfl)
  have hp (u v : ClusterVertex) :
      CurrentConnectedIn (internalPorts S) q u v ↔ CurrentConnectedIn (internalPorts S) w u v := by
    constructor <;> rintro ⟨hu, hv', hus, hvs, hpath⟩
    · exact ⟨(hv _ hus).mp hu, (hv _ hvs).mp hv', hus, hvs,
        ReflTransGen.mono (fun a b h => ⟨h.1, h.2.1, (hadj a b h.1 h.2.1).mp h.2.2⟩) _ _ hpath⟩
    · exact ⟨(hv _ hus).mpr hu, (hv _ hvs).mpr hv', hus, hvs,
        ReflTransGen.mono (fun a b h => ⟨h.1, h.2.1, (hadj a b h.1 h.2.1).mpr h.2.2⟩) _ _ hpath⟩
  exact exists_congr fun p => exists_congr fun r => hp (some (x, p)) (some (y, r))

private theorem escape_cylinder_controls (S : Finset Site) (s : ℕ) {q w : TangledPair Site}
    (hc : ∀ a ∈ box (s + 1), ∀ b ∈ box (s + 1),
      q.1.1 s(some a, some b) = w.1.1 s(some a, some b) ∧
      q.1.2 s(some a, some b) = w.1.2 s(some a, some b))
    (ht : ∀ a ∈ box (s + 1), q.2 a = w.2 a) :
    q ∈ shellEscape S s ↔ w ∈ shellEscape S s := by
  simp only [shellEscape, Set.mem_iUnion]
  exact exists_congr fun x => exists_congr fun y => connection_controls _ x y hc ht

private theorem escapeThrough_cylinder (T : Finset Site) (b s : ℕ) : IsCurrentCylinder (escapeThrough T b s) := by
  classical
  let S := box (b + s + 1)
  let F : Finset (Edge (Option Site)) := (S ×ˢ S).image fun t => s(some t.1, some t.2)
  refine ⟨F, S, fun q w hc ht => ?_⟩
  simp only [escapeThrough, Set.mem_iInter]
  refine forall_congr' fun i => escape_cylinder_controls T (b + i) ?_ ?_
  · intro a ha z hz
    have hi : b + (i : ℕ) + 1 ≤ b + s + 1 := by omega
    exact hc _ (Finset.mem_image.mpr
      ⟨(a, z), Finset.mem_product.mpr ⟨box_mono hi ha, box_mono hi hz⟩, rfl⟩)
  · intro a ha
    exact ht a (box_mono (by omega) ha)

private theorem some_percolates_of_escape {q : TangledPair Site} (hq : HasLatticeSupport q)
    (S : Finset Site) (b : ℕ)
    (h : ∀ s, q ∈ shellEscape S (b + s)) : ∃ x : S, q ∈ ReachesInfinity x := by
  classical
  let W := (siteLift (↑S : Set Site) ∩ (clusterGraph q).vertices)
  by_contra hp
  have hC (u : ClusterVertex) (hu : u ∈ W) :
      {v | CurrentConnected q u v}.Finite := by
    apply Set.not_infinite.mp
    intro hi
    obtain ⟨x, p, rfl⟩ := cluster_vertex_some hu.2
    exact hp ⟨⟨x, hu.1⟩, p, hi⟩
  have hV : (⋃ u ∈ W, {v | CurrentConnected q u v}).Finite :=
    (finite_lift_vertices hq S).biUnion hC
  have hb : ∀ᶠ n in atTop, ∀ v ∈ hV.toFinset, v.elim True (fun z => z.1 ∈ box n) := by
    apply (eventually_all_finset _).mpr
    intro v _
    cases v with
    | none => exact Filter.Eventually.of_forall fun _ => trivial
    | some z => exact eventually_mem_box z.1
  obtain ⟨n, hn⟩ := hb.exists
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (h n)
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
  obtain ⟨p, r, hc⟩ := hy
  have hmem : some (y.val, r) ∈ hV.toFinset :=
    hV.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨some (x.val, p),
      Set.mem_iUnion.mpr ⟨⟨x.property, hc.1⟩, connected_of_connectedIn hc⟩⟩)
  exact (Finset.mem_sdiff.mp y.property).2 (box_mono (Nat.le_add_left _ _) (hn _ hmem))

public theorem escapeThrough_measurable (hm : current_events_measurable) (S : Finset Site)
    (b s : ℕ) : MeasurableSet (escapeThrough S b s) :=
  MeasurableSet.iInter fun i => escape_measurable hm S (b + i)

/-- Uniform escape from a fixed finite set forces positive percolation from
some site of that set. Translation invariance moves that site to the origin. -/
public theorem percolation_of_escape {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P)
    (hm : current_events_measurable) (hSup : ∀ᵐ q ∂P, HasLatticeSupport q)
    (hMix : IsTangledMixing P) (S : Finset Site) (b : ℕ)
    {d : ℝ≥0∞} (hd : 0 < d)
    (h : ∀ s, ∀ᶠ r in atTop, d ≤ mixedLaw g lam ρ r (escapeThrough S b s)) :
    0 < P (ReachesInfinity 0) := by
  let : IsProbabilityMeasure P := hP.1
  have hlim (s : ℕ) : d ≤ P (escapeThrough S b s) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (hP.2.2 _ (escapeThrough_measurable hm S b s) (escapeThrough_cylinder S b s)) (h s)
  have he := (escapeThrough_antitone S b).measure_iInter (μ := P)
    (fun s => (escapeThrough_measurable hm S b s).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  have hsub : P (⋂ s, escapeThrough S b s) ≤ P (⋃ x : S, ReachesInfinity x) := by
    apply measure_mono_ae
    filter_upwards [hSup] with q hq he
    apply Set.mem_iUnion.mpr
    apply some_percolates_of_escape hq S b
    intro s
    exact Set.mem_iInter.mp (Set.mem_iInter.mp he s) ⟨s, Nat.lt_succ_self _⟩
  rw [he] at hsub
  have hpos := hd.trans_le ((le_iInf hlim).trans hsub)
  by_contra! hzero
  have hz (x : S) : P (ReachesInfinity (x : Site)) = 0 := by
    rw [← zero_add (x : Site), ← reachesInfinity_shift x 0,
      ← Measure.map_apply (hMix.1 x).1 (hm.2.2.1 0), (hMix.1 x).2]
    exact le_antisymm hzero bot_le
  rw [measure_iUnion_null hz] at hpos
  exact lt_irrefl _ hpos

end Phi44.Proofs.GPPSMag
