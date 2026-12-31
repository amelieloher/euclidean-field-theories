module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
import Phi44.Proofs.Foundations.GPPS.Cluster.Boundary
import Phi44.Proofs.Foundations.GPPS.Cluster.InsertionLaw

/-! # Uniqueness of the mixed plus/free infinite current cluster

GPPS Proposition 5.12, pp. 51–53, for the lattice model at phi44.tex,
lines 2701–2703 and 2773–2781.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs

open GPPS GPPSCluster

private theorem finite_infinite_witnesses_in_box {q : ClusterPair} {k : ℕ}
    (v : Fin k → ClusterVertex) (hv : ∀ i, InInfiniteCluster q (v i)) :
    ∃ r : ℕ, ∀ i, v i ∈ siteLift (↑(box r) : Set Site) := by
  have he (i : Fin k) : ∀ᶠ r : ℕ in atTop, v i ∈ siteLift (↑(box r) : Set Site) := by
    obtain ⟨x, p, he⟩ := cluster_vertex_some (infiniteIn_connected (hv i)).1
    rw [he]
    exact GPPSLimit.eventually_mem_box x
  exact (eventually_all.mpr he).exists

private theorem not_distinct_two_iff {q : ClusterPair} :
    ¬ distinctInfinite univ 2 q ↔ AtMostOneInfiniteCluster q := by
  constructor
  · intro hn u v hu hv
    by_contra hc
    let w : Fin 2 → ClusterVertex := ![u, v]
    refine hn ⟨w, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨trivial, hu⟩
      · exact ⟨trivial, hv⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hc
      · exact fun h => hc (connectedIn_symm h)
      · exact (hij rfl).elim
  · rintro h ⟨v, hv, hc⟩
    exact hc (show (0 : Fin 2) ≠ 1 by decide) (h (v 0) (v 1) (hv 0).2 (hv 1).2)

private theorem clusters_meet_box_of_two {q : ClusterPair}
    (h₂ : distinctInfinite univ 2 q) (h₃ : ¬ distinctInfinite univ 3 q) :
    ∃ r : ℕ, infiniteClustersMeet (siteLift (↑(box r) : Set Site)) q := by
  obtain ⟨v, hv, hneq⟩ := h₂
  obtain ⟨r, hr⟩ := finite_infinite_witnesses_in_box v (fun i => (hv i).2)
  refine ⟨r, fun u hu => ?_⟩
  by_cases h₀ : CurrentConnected q u (v 0)
  · exact ⟨v 0, hr 0, h₀⟩
  by_cases h₁ : CurrentConnected q u (v 1)
  · exact ⟨v 1, hr 1, h₁⟩
  exfalso
  let w : Fin 3 → ClusterVertex := ![v 0, v 1, u]
  refine h₃ ⟨w, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨trivial, (hv 0).2⟩
    · exact ⟨trivial, (hv 1).2⟩
    · exact ⟨trivial, hu⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hneq (by decide : (0 : Fin 2) ≠ 1)
    · exact fun h => h₀ (connectedIn_symm h)
    · exact hneq (by decide : (1 : Fin 2) ≠ 0)
    · exact (hij rfl).elim
    · exact fun h => h₁ (connectedIn_symm h)
    · exact h₀
    · exact h₁
    · exact (hij rfl).elim

private theorem cluster_count_tail_zero_or_one
    {P : Measure ClusterPair} [IsProbabilityMeasure P] (hM : current_events_measurable)
    (hMix : IsTangledMixing P) (k : ℕ) :
    P {q | distinctInfinite univ k q} = 0 ∨ P {q | distinctInfinite univ k q} = 1 := by
  apply mixing_event_zero_or_one hMix (measurable_distinctInfinite hM univ k)
  intro a
  ext q
  exact distinctInfinite_univ_shift a q k

private theorem three_clusters_null
    (h1 : GPPSCurrentExpansion.Stmt) (h2 : GPPSPositivityOfTanglings.Stmt)
    {g lam : ℝ} (hg : 0 < g) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {P : Measure ClusterPair} (hP : IsMixedCurrentLimit g lam ρ P)
    (hM : current_events_measurable) (hMix : IsTangledMixing P)
    (hs : ∀ᵐ q ∂P, HasLatticeSupport q)
    (hd : (∫⁻ q, (latticeDegree q 0 : ℝ≥0∞) ∂P) < ⊤) :
    P {q | distinctInfinite univ 3 q} = 0 := by
  have := hP.1
  let A (r : ℕ) : Set ClusterPair :=
    {q | distinctInfinite (siteLift (↑(box r) : Set Site)) 3 q} ∩ {q | HasLatticeSupport q}
  have hA : (⋃ r, A r) = {q | distinctInfinite univ 3 q} ∩ {q | HasLatticeSupport q} := by
    ext q
    constructor
    · rintro h
      obtain ⟨r, ⟨v, hv, hd⟩, hs⟩ := mem_iUnion.mp h
      exact ⟨⟨v, fun i => ⟨trivial, (hv i).2⟩, hd⟩, hs⟩
    · rintro ⟨⟨v, hv, hd⟩, hs⟩
      obtain ⟨r, hr⟩ := finite_infinite_witnesses_in_box v (fun i => (hv i).2)
      exact mem_iUnion.mpr ⟨r, ⟨v, fun i => ⟨hr i, (hv i).2⟩, hd⟩, hs⟩
  by_contra hpos
  have hu : P (⋃ r, A r) ≠ 0 := by
    rw [hA, inter_comm, P.measure_inter_eq_of_ae
      (t := {q | HasLatticeSupport q}) (s := {q | distinctInfinite univ 3 q}) hs]
    exact hpos
  obtain ⟨r, hr⟩ := exists_measure_pos_of_not_measure_iUnion_null hu
  have hco := positive_completeInsertion h1 h2 hg hρ hP (box r)
    (measurable_coarseTrifurcation hM (siteLift (↑(box r) : Set Site))) hr
    (fun _ _ q hq hcounts => insertion_coarse hq.2 (box_latticeConnected r) hq.1 hcounts)
  exact hco.ne' (coarseTrifurcation_null hM hMix hs hd r)

/-- GPPS Proposition 5.12 for the mixed plus/free current law. -/
public theorem gppsUniqueInfiniteCluster_of (h1 : Phi44.GPPSCurrentExpansion.Stmt)
    (h2 : Phi44.GPPSPositivityOfTanglings.Stmt) (h3 : Phi44.GPPSMixedCurrentLimit.Stmt) :
    Phi44.GPPSUniqueInfiniteCluster.Stmt := by
  intro g hg lam ρ hρ P hP
  have := hP.1
  obtain ⟨_, _, hM, hLimit⟩ := h3 g hg lam
  obtain ⟨hMix, hgood, hd⟩ := (hLimit ρ hρ).2 P hP
  have hs : ∀ᵐ q ∂P, HasLatticeSupport q := hgood.mono fun _ h => h.1
  let E := {q | distinctInfinite univ 2 q}
  have hE : MeasurableSet E := measurable_distinctInfinite hM univ 2
  rcases cluster_count_tail_zero_or_one hM hMix 2 with he | he
  · have hh : ∀ᵐ q ∂P, q ∉ E := ae_iff.mpr (by
      simp only [not_not]
      exact he)
    exact hh.mono fun _ h => not_distinct_two_iff.mp h
  · change P E = 1 at he
    have hnull : P Eᶜ = 0 := by rw [measure_compl hE (measure_ne_top _ _), he, measure_univ, tsub_self]
    let A (r : ℕ) : Set ClusterPair :=
      {q | infiniteClustersMeet (siteLift (↑(box r) : Set Site)) q} ∩ {q | HasLatticeSupport q}
    have hA (r : ℕ) : P (A r) = 0 := by
      by_contra h
      have hpos := positive_completeInsertion h1 h2 hg hρ hP (box r) hM.2.2.2.1
        (pos_iff_ne_zero.mpr h) (fun _ _ q hq hcounts =>
          insertion_atMostOne hq.2 (box_latticeConnected r) hq.1 hcounts)
      exact hpos.ne' (le_antisymm (hnull ▸ measure_mono
        (show {q | AtMostOneInfiniteCluster q} ⊆ Eᶜ from
          fun _ h => not_distinct_two_iff.mpr h)) bot_le)
    have hAN : P (⋃ r, A r) = 0 := measure_iUnion_null hA
    have h3N := three_clusters_null h1 h2 hg hρ hP hM hMix hs (hd 0)
    have htwo : ∀ᵐ q ∂P, q ∈ E := ae_iff.mpr hnull
    have hthree : ∀ᵐ q ∂P, ¬ distinctInfinite univ 3 q :=
      ae_iff.mpr (by simpa only [not_not] using h3N)
    have hnotA : ∀ᵐ q ∂P, q ∉ ⋃ r, A r :=
      ae_iff.mpr (by
        simp only [not_not]
        exact hAN)
    filter_upwards [htwo, hthree, hs, hnotA] with q hq hq3 hqs hn
    obtain ⟨r, hr⟩ := clusters_meet_box_of_two hq hq3
    exact (hn (mem_iUnion.mpr ⟨r, hr, hqs⟩)).elim

end Phi44.Proofs
