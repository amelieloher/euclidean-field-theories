module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Translation

/-! # Measurable cluster counts and coarse trifurcation events -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS

private theorem measurable_const_prop {p : Prop} : MeasurableSet {_q : ClusterPair | p} := by
  by_cases h : p <;> simp [h]

private theorem measurable_imp {p r : ClusterPair → Prop}
    (hp : MeasurableSet {q | p q}) (hr : MeasurableSet {q | r q}) :
    MeasurableSet {q | p q → r q} := by
  have he : {q | p q → r q} = {q | p q}ᶜ ∪ {q | r q} := by
    ext q
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  rw [he]
  exact hp.compl.union hr

private theorem measurable_exists {ι : Type*} [Countable ι] {p : ι → ClusterPair → Prop}
    (h : ∀ i, MeasurableSet {q | p i q}) : MeasurableSet {q | ∃ i, p i q} := by
  have he : {q | ∃ i, p i q} = ⋃ i, {q | p i q} := by ext q; simp
  rw [he]
  exact MeasurableSet.iUnion h

private theorem measurable_forall {ι : Type*} [Countable ι] {p : ι → ClusterPair → Prop}
    (h : ∀ i, MeasurableSet {q | p i q}) : MeasurableSet {q | ∀ i, p i q} := by
  have he : {q | ∀ i, p i q} = ⋂ i, {q | p i q} := by ext q; simp
  rw [he]
  exact MeasurableSet.iInter h

private theorem infinite_iff_finsets (S : Set ClusterVertex) :
    S.Infinite ↔ ∀ n : ℕ, ∃ t : Finset ClusterVertex, t.card = n ∧ ∀ v ∈ t, v ∈ S := by
  constructor
  · intro h n
    obtain ⟨t, hsub, hc⟩ := h.exists_subset_card_eq n
    exact ⟨t, hc, fun v hv => hsub hv⟩
  · intro h hf
    obtain ⟨t, hc, hsub⟩ := h (hf.toFinset.card + 1)
    have hle := Finset.card_le_card (show t ⊆ hf.toFinset from
      fun v hv => hf.mem_toFinset.mpr (hsub v hv))
    omega

public theorem measurable_infiniteIn (h : current_events_measurable) (W : Set ClusterVertex)
    (u : ClusterVertex) : MeasurableSet {q | infiniteIn W q u} := by
  simp only [infiniteIn, infinite_iff_finsets, Set.mem_ofPred_eq]
  exact measurable_forall fun _ => measurable_exists fun _ => measurable_const_prop.inter <|
    measurable_forall fun v => measurable_imp measurable_const_prop (h.1 W u v)

/-- At least k distinct infinite clusters meet the indicated lift. -/
@[expose] public def distinctInfinite (W : Set ClusterVertex) (k : ℕ) (q : ClusterPair) : Prop :=
  ∃ v : Fin k → ClusterVertex, (∀ i, v i ∈ W ∧ InInfiniteCluster q (v i)) ∧
    Pairwise fun i j => ¬ CurrentConnected q (v i) (v j)

public theorem measurable_distinctInfinite (h : current_events_measurable)
    (W : Set ClusterVertex) (k : ℕ) : MeasurableSet {q | distinctInfinite W k q} := by
  apply measurable_exists
  intro v
  apply MeasurableSet.inter
  · exact measurable_forall fun i => measurable_const_prop.inter (h.2.1 (v i))
  · exact measurable_forall fun i => measurable_forall fun j => measurable_imp measurable_const_prop
      (h.1 Set.univ (v i) (v j)).compl

public theorem distinctInfinite_univ_shift (a : Site) (q : ClusterPair) (k : ℕ) :
    distinctInfinite Set.univ k (shiftTangled a q) ↔ distinctInfinite Set.univ k q := by
  let e := translateVertex a
  have hi (u : ClusterVertex) :
      InInfiniteCluster (shiftTangled a q) u ↔ InInfiniteCluster q (e u) := by
    simpa only [Set.preimage_univ, infiniteIn, InInfiniteCluster, CurrentConnected, e] using infiniteIn_shift_iff a q Set.univ u
  have hc (u v : ClusterVertex) :
      CurrentConnected (shiftTangled a q) u v ↔ CurrentConnected q (e u) (e v) := by
    simpa only [Set.preimage_univ, CurrentConnected, e] using connectedIn_shift_iff a q Set.univ u v
  constructor
  · rintro ⟨v, hv, hd⟩
    exact ⟨e ∘ v, fun i => ⟨trivial, (hi _).mp (hv i).2⟩,
      fun i j hij h => hd hij ((hc _ _).mpr h)⟩
  · rintro ⟨v, hv, hd⟩
    refine ⟨e.symm ∘ v, fun i => ⟨trivial, (hi _).mpr ?_⟩, fun i j hij h => hd hij ?_⟩
    · simpa only [Function.comp_apply, e.apply_symm_apply] using (hv i).2
    · simpa only [Function.comp_apply, e.apply_symm_apply] using (hc _ _).mp h

/-- All infinite clusters are represented among the vertices over W. -/
@[expose] public def infiniteClustersMeet (W : Set ClusterVertex) (q : ClusterPair) : Prop :=
  ∀ u, InInfiniteCluster q u → ∃ v ∈ W, CurrentConnected q u v

/-- The nonempty lift is connected and has three pairwise disconnected
infinite branches after removal. Each branch touches the lift. -/
@[expose] public def coarseTrifurcation (W : Set ClusterVertex) (q : ClusterPair) : Prop :=
  ∃ u, CurrentConnectedIn W q u u ∧
    (∀ v, CurrentConnectedIn W q v v → CurrentConnectedIn W q u v) ∧
    ∃ b : Fin 3 → ClusterVertex,
      (∀ i, infiniteIn Wᶜ q (b i) ∧ CurrentConnectedIn (insert (b i) W) q u (b i)) ∧
      Pairwise fun i j => ¬ CurrentConnectedIn Wᶜ q (b i) (b j)

public theorem measurable_coarseTrifurcation (h : current_events_measurable) (W : Set ClusterVertex) :
    MeasurableSet {q | coarseTrifurcation W q} := by
  apply measurable_exists
  intro u
  refine (h.1 W u u).inter ((measurable_forall fun v => measurable_imp (h.1 W v v) (h.1 W u v)).inter ?_)
  apply measurable_exists
  intro b
  exact (measurable_forall fun i =>
    (measurable_infiniteIn h Wᶜ (b i)).inter (h.1 (insert (b i) W) u (b i))).inter
      (measurable_forall fun i => measurable_forall fun j => measurable_imp measurable_const_prop
        (h.1 Wᶜ (b i) (b j)).compl)

public theorem coarseTrifurcation_shift (a : Site) (q : ClusterPair) (W : Set ClusterVertex) :
    coarseTrifurcation ((translateVertex a) ⁻¹' W) (shiftTangled a q) ↔ coarseTrifurcation W q := by
  let e := translateVertex a
  have hc (Z : Set ClusterVertex) (u v : ClusterVertex) :
      CurrentConnectedIn (e ⁻¹' Z) (shiftTangled a q) u v ↔ CurrentConnectedIn Z q (e u) (e v) :=
    connectedIn_shift_iff a q Z u v
  have he (v : ClusterVertex) : e ⁻¹' (insert (e v) W) = insert v (e ⁻¹' W) := by
    ext x
    simp [e.injective.eq_iff]
  have hi (u : ClusterVertex) :
      infiniteIn (e ⁻¹' W)ᶜ (shiftTangled a q) u ↔ infiniteIn Wᶜ q (e u) :=
    infiniteIn_shift_iff a q Wᶜ u
  constructor
  · rintro ⟨u, hu, hall, b, hb, hd⟩
    refine ⟨e u, (hc W _ _).mp hu, ?_, e ∘ b, fun i =>
      ⟨(hi _).mp (hb i).1, (hc (insert (e (b i)) W) _ _).mp (he _ ▸ (hb i).2)⟩,
      fun i j hij h => hd hij ((hc Wᶜ _ _).mpr h)⟩
    intro v hv
    have hv' : CurrentConnectedIn W q (e (e.symm v)) (e (e.symm v)) := by simpa using hv
    simpa using (hc W _ _).mp (hall _ ((hc W _ _).mpr hv'))
  · rintro ⟨u, hu, hall, b, hb, hd⟩
    refine ⟨e.symm u, (hc W _ _).mpr (by simpa using hu), ?_, e.symm ∘ b, ?_, ?_⟩
    · intro v hv
      apply (hc W _ _).mpr
      simpa using hall _ ((hc W _ _).mp hv)
    · intro i
      change infiniteIn (e ⁻¹' W)ᶜ (shiftTangled a q) (e.symm (b i)) ∧
        CurrentConnectedIn (insert (e.symm (b i)) (e ⁻¹' W)) (shiftTangled a q) (e.symm u) (e.symm (b i))
      refine ⟨(hi _).mpr (by simpa using (hb i).1), ?_⟩
      rw [← he]
      apply (hc _ _ _).mpr
      simpa using (hb i).2
    · intro i j hij h
      exact hd hij (by simpa using (hc Wᶜ _ _).mp h)

/-- An invariant measurable event under the mixing current law has mass
zero or one. -/
public theorem mixing_event_zero_or_one {P : Measure ClusterPair} [IsProbabilityMeasure P]
    (hP : IsTangledMixing P) {E : Set ClusterPair} (hE : MeasurableSet E)
    (hshift : ∀ a, shiftTangled a ⁻¹' E = E) : P E = 0 ∨ P E = 1 := by
  have hinf : Infinite Site := Infinite.of_injective (fun z : ℤ => fun _ : Fin 4 => z)
    (fun x y h => congrFun h 0)
  have ht := hP.2 E E hE hE
  simp only [hshift, inter_self] at ht
  have he := tendsto_nhds_unique (tendsto_const_nhds (x := P E)) ht
  have hf : (P E).toReal = (P E).toReal * (P E).toReal := by
    rw [← ENNReal.toReal_mul, ← he]
  have hcase : (P E).toReal = 0 ∨ (P E).toReal = 1 := by
    have hh : (P E).toReal * ((P E).toReal - 1) = 0 := by linarith only [hf]
    exact (mul_eq_zero.mp hh).imp id sub_eq_zero.mp
  exact hcase.imp (fun h => ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (measure_ne_top P E))
    (fun h => by
      have hh := congrArg ENNReal.ofReal h
      simpa only [ENNReal.ofReal_toReal (measure_ne_top P E), ENNReal.ofReal_one] using hh)

end Phi44.Proofs.GPPSCluster
