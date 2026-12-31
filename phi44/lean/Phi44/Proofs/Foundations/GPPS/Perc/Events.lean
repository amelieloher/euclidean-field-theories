module

public import Phi44.Statements.Foundations.Fnd.GPPS.Magnetisation
public import Phi44.Proofs.Foundations.GPPS.Cluster.Translation
import Phi44.Proofs.Foundations.GPPS.Cluster.Boxes
import Phi44.Proofs.Foundations.GPPS.Limit.Box
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Localized connection events for GPPS Lemma 6.6 -/

open Filter MeasureTheory Set Relation
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSPerc

open Phi44.GPPS Phi44.Proofs.GPPSCluster Phi44.Proofs.GPPSLimit

/-- Both sites of each bond label are in the localization box. -/
@[expose] public def internalPorts (S : Finset Site) : Set ClusterVertex
  | some (x, (_, .inl (some z, _))) => x ∈ S ∧ z ∈ S
  | _ => False

@[expose] public def connectionIn (S : Finset Site) (x y : Site) : Set ClusterPair :=
  {q | ∃ p r, CurrentConnectedIn (internalPorts S) q (some (x, p)) (some (y, r))}

@[expose] public def connection (x y : Site) : Set ClusterPair :=
  {q | ∃ p r, CurrentConnected q (some (x, p)) (some (y, r))}

private theorem measurable_connectionIn (hm : current_events_measurable) (S : Finset Site) (x y : Site) :
    MeasurableSet (connectionIn S x y) := by
  convert MeasurableSet.iUnion (fun p : ColouredPort Site =>
    MeasurableSet.iUnion (fun r : ColouredPort Site => hm.1 (internalPorts S) (some (x, p)) (some (y, r)))) using 1
  ext q
  simp [connectionIn]

public theorem measurable_connection (hm : current_events_measurable) (x y : Site) :
    MeasurableSet (connection x y) := by
  convert MeasurableSet.iUnion (fun p : ColouredPort Site =>
    MeasurableSet.iUnion (fun r : ColouredPort Site => hm.1 univ (some (x, p)) (some (y, r)))) using 1
  ext q
  simp [connection, CurrentConnected]

private theorem vertex_eventually_internal {q : ClusterPair} {u : ClusterVertex}
    (hu : u ∈ (clusterGraph q).vertices) : ∀ᶠ n in atTop, u ∈ internalPorts (box n) := by
  cases u with
  | none => exact (Bool.noConfusion (show false = true from hu))
  | some v =>
    obtain ⟨x, c, port⟩ := v
    cases port with
    | inl zi =>
      obtain ⟨z, i⟩ := zi
      cases z with
      | none => exact (Bool.noConfusion (show false = true from hu.2.1))
      | some z => exact (eventually_mem_box x).and (eventually_mem_box z)
    | inr i => cases c <;> exact (Nat.not_lt_zero _ hu.2).elim

private theorem path_eventually_internal {q : ClusterPair} {u v : ClusterVertex}
    (h : CurrentConnected q u v) :
    ∀ᶠ n in atTop, CurrentConnectedIn (internalPorts (box n)) q u v := by
  obtain ⟨hu, _, _, _, hp⟩ := h
  induction hp with
  | refl =>
    filter_upwards [vertex_eventually_internal hu] with n hn
    exact connectedIn_refl hu hn
  | @tail a b hp hab ih =>
    have e : ClusterAdj q a b := hab.2.2
    filter_upwards [ih e.1 trivial, vertex_eventually_internal e.2.1] with n hn hb
    exact connectedIn_trans hn (connectedIn_of_adj e hn.2.2.2.1 hb)

private theorem iUnion_connectionIn (x y : Site) :
    (⋃ n, connectionIn (box n) x y) = connection x y := by
  ext q
  constructor
  · intro h
    obtain ⟨n, p, r, h⟩ := Set.mem_iUnion.mp h
    exact ⟨p, r, connected_of_connectedIn h⟩
  · rintro ⟨p, r, h⟩
    obtain ⟨n, hn⟩ := (path_eventually_internal h).exists
    exact Set.mem_iUnion.mpr ⟨n, p, r, hn⟩

private theorem connectionIn_mono (x y : Site) : Monotone fun n => connectionIn (box n) x y := by
  intro n m hnm q
  rintro ⟨p, r, hp⟩
  refine ⟨p, r, connectedIn_mono hp ?_⟩
  rintro (_ | ⟨x, c, ⟨⟨(_ | z), i⟩ | i⟩⟩) h
  · exact h.elim
  · exact h.elim
  · exact ⟨box_mono hnm h.1, box_mono hnm h.2⟩
  · exact h.elim

private theorem reachesInfinity_shift (a x : Site) :
    shiftTangled a ⁻¹' ReachesInfinity x = ReachesInfinity (x + a) := by
  ext q
  change (∃ p : ColouredPort Site, infiniteIn univ (shiftTangled a q) (some (x, p))) ↔
    ∃ p : ColouredPort Site, infiniteIn univ q (some (x + a, p))
  have he (p : ColouredPort Site) :
      infiniteIn univ (shiftTangled a q) (some (x, p)) ↔
        infiniteIn univ q (some (x + a, shiftPort a p)) := by
    simpa only [Set.preimage_univ, translateVertex, Equiv.coe_fn_mk, Option.map_some] using
      (infiniteIn_shift_iff a q univ (some (x, p)))
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, (he p).mp hp⟩
  · rintro ⟨⟨c, (⟨(_ | z), i⟩ | i)⟩, hp⟩
    · exact ⟨(c, .inl (none, i)), (he _).mpr hp⟩
    · refine ⟨(c, .inl (some (z - a), i)), (he _).mpr ?_⟩
      simpa only [shiftPort, Sum.elim_inl, Option.map_some, sub_add_cancel] using hp
    · exact ⟨(c, .inr i), (he _).mpr hp⟩

/-- The lower bound from mixing and almost-sure cluster uniqueness in (6.5). -/
public theorem distant_connection_lower {P : Measure ClusterPair}
    (hm : current_events_measurable) (hMix : IsTangledMixing P)
    (hUnique : ∀ᵐ q ∂P, AtMostOneInfiniteCluster q)
    (x : Site) (hp : 0 < P (ReachesInfinity x)) :
    ∃ d : ℝ≥0∞, 0 < d ∧ ∀ᶠ y in cofinite, d < P (connection x y) := by
  have hZero : P (ReachesInfinity 0) = P (ReachesInfinity x) := by
    rw [← zero_add x, ← reachesInfinity_shift x 0,
      ← Measure.map_apply (hMix.1 x).1 (hm.2.2.1 0), (hMix.1 x).2]
  let b := P (ReachesInfinity x) * P (ReachesInfinity 0)
  have hb : 0 < b := ENNReal.mul_pos hp.ne' (hZero ▸ hp).ne'
  obtain ⟨d, hd, hdb⟩ := exists_between hb
  refine ⟨d, hd, ?_⟩
  filter_upwards [(hMix.2 _ _ (hm.2.2.1 x) (hm.2.2.1 0)).eventually (Ioi_mem_nhds hdb)] with y hy
  refine hy.trans_le (measure_mono_ae ?_)
  filter_upwards [hUnique] with q hu hq
  rw [reachesInfinity_shift, zero_add] at hq
  obtain ⟨p, hp⟩ := hq.1
  obtain ⟨r, hr⟩ := hq.2
  exact ⟨p, r, hu _ _ hp hr⟩

public theorem internalPorts_form {S : Finset Site} {u : ClusterVertex}
    (hu : u ∈ internalPorts S) :
    ∃ x ∈ S, ∃ z ∈ S, ∃ (c : Bool) (i : ℕ), u = some (x, (c, .inl (some z, i))) := by
  cases u with
  | none => exact hu.elim
  | some v =>
    obtain ⟨x, c, port⟩ := v
    cases port with
    | inl zi =>
      obtain ⟨z, i⟩ := zi
      cases z with
      | none => exact hu.elim
      | some z => exact ⟨x, hu.1, z, hu.2, c, i, rfl⟩
    | inr i => exact hu.elim

private theorem connectionIn_cylinder (S : Finset Site) (x y : Site) :
    IsCurrentCylinder (connectionIn S x y) := by
  classical
  let F : Finset (Edge (Option Site)) := (S ×ˢ S).image fun t => s(some t.1, some t.2)
  refine ⟨F, S, fun q w hc ht => ?_⟩
  have he (a b : Site) (ha : a ∈ S) (hb : b ∈ S) (c : Bool) :
      (if c then q.1.2 else q.1.1) s(some a, some b) =
        (if c then w.1.2 else w.1.1) s(some a, some b) := by
    have hab : (a, b) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨ha, hb⟩
    have hh := hc _ (Finset.mem_image_of_mem _ hab)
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

@[expose] public def largeDegree (M : ℕ) (x : Site) : Set ClusterPair :=
  {q | M < latticeDegree q x}

private theorem measurable_largeDegree (hm : current_events_measurable) (M : ℕ) (x : Site) :
    MeasurableSet (largeDegree M x) := by
  have h : MeasurableSet ((fun q : ClusterPair => (latticeDegree q x : ℝ≥0∞)) ⁻¹' Ioi (M : ℝ≥0∞)) :=
    (hm.2.2.2.2 x) measurableSet_Ioi
  convert h using 1
  ext q
  change M < latticeDegree q x ↔ (M : ℝ≥0∞) < latticeDegree q x
  exact_mod_cast Iff.rfl

private theorem largeDegree_cylinder (M : ℕ) (x : Site) : IsCurrentCylinder (largeDegree M x) := by
  classical
  let F : Finset (Edge (Option Site)) :=
    (Finset.univ.image fun k : Fin 4 => s(some x, some (x + unitVec k))) ∪
      (Finset.univ.image fun k : Fin 4 => s(some x, some (x - unitVec k)))
  refine ⟨F, ∅, fun q w h _ => ?_⟩
  have he : latticeDegree q x = latticeDegree w x := by
    unfold latticeDegree
    apply Finset.sum_congr rfl
    intro k hk
    have hp := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
    have hm := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
    dsimp only
    rw [hp.1, hp.2, hm.1, hm.2]
  change M < latticeDegree q x ↔ M < latticeDegree w x
  rw [he]

private theorem uniform_degree_cutoff {P : Measure ClusterPair} [IsProbabilityMeasure P]
    (hm : current_events_measurable) (hMix : IsTangledMixing P)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ x : Site, P (largeDegree M x) < ε := by
  have hempty : (⋂ M, largeDegree M 0) = ∅ := by
    ext q
    simp only [mem_iInter, largeDegree, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => (lt_irrefl _) (h (latticeDegree q 0))
  have ha : Antitone fun M => largeDegree M 0 :=
    fun _ _ h _ hq => h.trans_lt hq
  have hinf := ha.measure_iInter (μ := P) (fun M => (measurable_largeDegree hm M 0).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hinf
  obtain ⟨M, hM⟩ := iInf_lt_iff.mp (hinf ▸ hε)
  refine ⟨M, fun x => ?_⟩
  have he : shiftTangled x ⁻¹' largeDegree M 0 = largeDegree M x := by
    ext q
    change M < latticeDegree (shiftTangled x q) 0 ↔ M < latticeDegree q x
    rw [latticeDegree_shift, zero_add]
  rwa [← he, ← Measure.map_apply (hMix.1 x).1 (measurable_largeDegree hm M 0), (hMix.1 x).2]

@[expose] public def boundedConnection (S : Finset Site) (M : ℕ) (x y : Site) : Set ClusterPair :=
  (connectionIn S x y \ largeDegree M x) \ largeDegree M y

public theorem measurable_boundedConnection (hm : current_events_measurable)
    (S : Finset Site) (M : ℕ) (x y : Site) : MeasurableSet (boundedConnection S M x y) :=
  ((measurable_connectionIn hm S x y).diff (measurable_largeDegree hm M x)).diff
    (measurable_largeDegree hm M y)

private theorem cylinder_diff {E F : Set ClusterPair}
    (hE : IsCurrentCylinder E) (hF : IsCurrentCylinder F) : IsCurrentCylinder (E \ F) := by
  classical
  obtain ⟨A, X, hA⟩ := hE
  obtain ⟨B, Y, hB⟩ := hF
  refine ⟨A ∪ B, X ∪ Y, fun p q he hs => ?_⟩
  exact and_congr
    (hA p q (fun e h => he e (Finset.mem_union_left _ h)) (fun x h => hs x (Finset.mem_union_left _ h)))
    (not_congr (hB p q (fun e h => he e (Finset.mem_union_right _ h))
      (fun x h => hs x (Finset.mem_union_right _ h))))

/-- Localize the path and impose the common degree cutoff before taking the
finite-volume limit. A separate path box may be chosen for each pair. -/
public theorem boundedConnection_finite_lower {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure ClusterPair} (hP : IsMixedCurrentLimit g lam ρ P)
    (hm : current_events_measurable) (hMix : IsTangledMixing P)
    {d : ℝ≥0∞} (hd : 0 < d) :
    ∃ M : ℕ, ∀ x y, d < P (connection x y) →
      ∃ s : ℕ, ∀ᶠ r in atTop, d / 2 < mixedLaw g lam ρ r (boundedConnection (box s) M x y) := by
  let : IsProbabilityMeasure P := hP.1
  have hhalf : 0 < d / 2 := ENNReal.div_pos hd.ne' (by norm_num)
  have hquarter : 0 < d / 2 / 2 := ENNReal.div_pos hhalf.ne' (by norm_num)
  obtain ⟨M, hM⟩ := uniform_degree_cutoff hm hMix hquarter
  refine ⟨M, fun x y hxy => ?_⟩
  rw [← iUnion_connectionIn, (connectionIn_mono x y).measure_iUnion] at hxy
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hxy
  let E := boundedConnection (box s) M x y
  have hsub : connectionIn (box s) x y ⊆ E ∪ largeDegree M x ∪ largeDegree M y := by
    intro q hq
    by_cases hy : q ∈ largeDegree M y
    · exact Or.inr hy
    by_cases hx : q ∈ largeDegree M x
    · exact Or.inl (Or.inr hx)
    exact Or.inl (Or.inl ⟨⟨hq, hx⟩, hy⟩)
  have hbound := (measure_mono (μ := P) hsub).trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))
  have hlo : d / 2 < P E := by
    by_contra! hle
    have h := hbound.trans (add_le_add (add_le_add hle (hM x).le) (hM y).le)
    rw [add_assoc, ENNReal.add_halves, ENNReal.add_halves] at h
    exact (not_lt_of_ge h) hs
  refine ⟨s, (hP.2.2 E (measurable_boundedConnection hm _ _ _ _)
    (cylinder_diff (cylinder_diff (connectionIn_cylinder _ _ _) (largeDegree_cylinder _ _))
      (largeDegree_cylinder _ _))).eventually (Ioi_mem_nhds hlo)⟩

end Phi44.Proofs.GPPSPerc
