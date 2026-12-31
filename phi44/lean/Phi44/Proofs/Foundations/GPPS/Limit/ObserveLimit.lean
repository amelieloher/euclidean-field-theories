module

public import Phi44.Proofs.Foundations.GPPS.Limit.JointAtoms
public import Phi44.Proofs.Foundations.GPPS.Limit.Truncation
import Mathlib.MeasureTheory.Measure.Real

/-! # Removing the finite-count truncation in local observations -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Function Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private noncomputable def assignedCurrent (F : Finset (Edge (Option Site))) (u : F → ℕ) :
    Current (Option Site) :=
  Finsupp.onFinset F (fun e => if he : e ∈ F then u ⟨e, he⟩ else 0)
    (fun e he => by by_contra hn; exact he (dite_eq_right hn))

private theorem assignedCurrent_on (F : Finset (Edge (Option Site))) (u : F → ℕ) (e : F) :
    assignedCurrent F u e.val = u e := by
  simp only [assignedCurrent, Finsupp.onFinset_apply, dite_eq_left e.property]

private theorem assignedCurrent_support (F : Finset (Edge (Option Site))) (u : F → ℕ)
    (e : Edge (Option Site)) (he : assignedCurrent F u e ≠ 0) : e ∈ F :=
  Finsupp.support_onFinset_subset (Finsupp.mem_support_iff.mpr he)

/-- Local convergence for a rectangular observation. The bare test may
depend on fewer edges than those needed to determine the block laws. -/
public theorem mixed_law_observation_tendsto
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt) (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (F : Finset (Edge (Option Site)))
    (hF : ∀ e ∈ F, ∃ x y : Site, x ≠ y ∧ e = s(some x, some y))
    (A : Set BarePair)
    (hA : ∀ p q : BarePair, (∀ e ∈ F, p.1 e = q.1 e ∧ p.2 e = q.2 e) → (p ∈ A ↔ q ∈ A))
    (S : Finset Site) (hS : ∀ x ∈ S, latticeIncident x ⊆ F)
    (T : Site → Set BlockMatrix) (hT : ∀ x ∈ S, MeasurableSet (T x)) :
    ∃ b : ℝ≥0∞, b ≤ 1 ∧ Tendsto
      (fun r => mixedLaw g lam ρ r {q | q.1 ∈ A ∧ ∀ x ∈ S, q.2 x ∈ T x}) atTop (𝓝 b) := by
  classical
  let E : Set (TangledPair Site) := {q | q.1 ∈ A ∧ ∀ x ∈ S, q.2 x ∈ T x}
  let P := mixedLaw g lam ρ
  let (r : ℕ) : IsProbabilityMeasure (P r) := (mixed_law_is_probability he hg lam hρ r).2.2.2.2
  let Bad (N : ℕ) : Set (TangledPair Site) := {q | ∃ e ∈ F, ∃ c : Bool, N ≤ edgeCount q c e}
  let I (N : ℕ) := F → Fin N × Fin N
  let u (N : ℕ) (a : I N) := assignedCurrent F fun e => (a e).1.val
  let v (N : ℕ) (a : I N) := assignedCurrent F fun e => (a e).2.val
  let J (N : ℕ) (a : I N) :=
    if ((u N a : Edge (Option Site) → ℕ), (v N a : Edge (Option Site) → ℕ)) ∈ A then
      observedAtom F (u N a) (v N a) S T else ∅
  have hJ (N : ℕ) (a : I N) : MeasurableSet (J N a) := by
    unfold J
    split_ifs
    · exact measurable_observedAtom F (u N a) (v N a) S T hT
    · exact MeasurableSet.empty
  have hsub {N : ℕ} {a : I N} {q : TangledPair Site} (hq : q ∈ J N a) :
      q ∈ observedAtom F (u N a) (v N a) S T := by
    unfold J at hq
    split_ifs at hq with h
    · exact hq
    · exact hq.elim
  have hd (N : ℕ) : Pairwise (Disjoint on J N) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun q hqa hqb => hab ?_
    have ha := (hsub hqa).1
    have hb := (hsub hqb).1
    funext e
    apply Prod.ext
    · apply Fin.ext
      rw [← assignedCurrent_on F (fun z => (a z).1.val) e,
        ← assignedCurrent_on F (fun z => (b z).1.val) e]
      exact (ha.1 e.val e.property).symm.trans (hb.1 e.val e.property)
    · apply Fin.ext
      rw [← assignedCurrent_on F (fun z => (a z).2.val) e,
        ← assignedCurrent_on F (fun z => (b z).2.val) e]
      exact (ha.2 e.val e.property).symm.trans (hb.2 e.val e.property)
  have hcover (N : ℕ) : ⋃ a, J N a = E \ Bad N := by
    ext q
    constructor
    · intro h
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
      have hh := hsub ha
      have hA' : ((u N a : Edge (Option Site) → ℕ), (v N a : Edge (Option Site) → ℕ)) ∈ A := by
        by_contra h'
        exact (show q ∈ (∅ : Set (TangledPair Site)) by simpa only [J, ite_eq_right h'] using ha).elim
      refine ⟨⟨(hA _ _ (fun e he' => ⟨hh.1.1 e he', hh.1.2 e he'⟩)).mpr hA', hh.2⟩, ?_⟩
      rintro ⟨e, he', c, hc⟩
      let i : F := ⟨e, he'⟩
      cases c
      · change N ≤ q.1.1 e at hc
        rw [hh.1.1 e he', assignedCurrent_on F (fun z => (a z).1.val) i] at hc
        exact (Nat.not_lt_of_ge hc) (a i).1.isLt
      · change N ≤ q.1.2 e at hc
        rw [hh.1.2 e he', assignedCurrent_on F (fun z => (a z).2.val) i] at hc
        exact (Nat.not_lt_of_ge hc) (a i).2.isLt
    · rintro ⟨hq, hbad⟩
      let a (e : F) : Fin N × Fin N :=
        (⟨q.1.1 e, Nat.lt_of_not_ge fun h => hbad ⟨e, e.property, false, h⟩⟩,
         ⟨q.1.2 e, Nat.lt_of_not_ge fun h => hbad ⟨e, e.property, true, h⟩⟩)
      have h1 (e : F) : u N a e.val = q.1.1 e := assignedCurrent_on F _ e
      have h2 (e : F) : v N a e.val = q.1.2 e := assignedCurrent_on F _ e
      let z : BarePair := (u N a, v N a)
      have hqa : z ∈ A :=
        (hA q.1 z fun e he' => ⟨(h1 ⟨e, he'⟩).symm, (h2 ⟨e, he'⟩).symm⟩).mp hq.1
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      dsimp only [J]
      rw [ite_eq_left hqa]
      exact ⟨⟨fun e he' => (h1 ⟨e, he'⟩).symm, fun e he' => (h2 ⟨e, he'⟩).symm⟩, hq.2⟩
  have hl (N : ℕ) : ∃ t : ℝ, Tendsto (fun r => (P r).real (E \ Bad N)) atTop (𝓝 t) := by
    have hj (a : I N) : ∃ t : ℝ, Tendsto (fun r => (P r).real (J N a)) atTop (𝓝 t) := by
      by_cases h : ((u N a : Edge (Option Site) → ℕ), (v N a : Edge (Option Site) → ℕ)) ∈ A
      · rw [show J N a = observedAtom F (u N a) (v N a) S T by dsimp only [J]; rw [ite_eq_left h]]
        obtain ⟨b, hb, ht⟩ := observed_atoms_tendsto he hm hext hfkg hfree hg lam hρ F hF
          (u N a) (v N a) (assignedCurrent_support F _) (assignedCurrent_support F _) S hS T hT
        exact ⟨b.toReal, (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hb)).comp ht⟩
      · rw [show J N a = ∅ by dsimp only [J]; rw [ite_eq_right h]]
        simpa only [measureReal_empty] using (show ∃ t : ℝ, Tendsto (fun _ : ℕ => 0) atTop (𝓝 t) from
          ⟨0, tendsto_const_nhds⟩)
    choose t ht using hj
    refine ⟨∑ a, t a, ?_⟩
    apply (tendsto_finsetSum Finset.univ fun a _ => ht a).congr
    intro r
    rw [← hcover N, measureReal_iUnion_fintype (μ := P r) (hd N) (hJ N)
      (fun a => measure_ne_top (P r) (J N a))]
  have hdiff (r N : ℕ) :
      dist ((P r).real E) ((P r).real (E \ Bad N)) ≤ ((P r) (Bad N)).toReal := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono Set.sdiff_subset))]
    have hset : E ⊆ (E \ Bad N) ∪ Bad N := by
      intro q hq
      by_cases hb : q ∈ Bad N
      · exact Or.inr hb
      · exact Or.inl ⟨hq, hb⟩
    have hh := (measureReal_mono (μ := P r) hset).trans (measureReal_union_le _ _)
    change (P r).real E - (P r).real (E \ Bad N) ≤ (P r).real (Bad N)
    linarith only [hh]
  have hc : CauchySeq (fun r => (P r).real E) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp : (0 : ℝ) < ε / 4 := by positivity
    obtain ⟨N, hN⟩ := mixed_law_finite_edge_truncation he hm hext hfkg hfree hg lam hρ F
      (ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr hp)
    obtain ⟨t, ht⟩ := hl N
    have hevent : ∀ᶠ r in atTop, dist ((P r).real E) t < ε / 2 := by
      filter_upwards [hN, Metric.tendsto_nhds.mp ht (ε / 4) hp] with r hr hs
      have ht' : ((P r) (Bad N)).toReal < ε / 4 := by
        rw [← ENNReal.toReal_ofReal hp.le]
        exact ENNReal.toReal_lt_toReal (measure_ne_top (P r) _) ENNReal.ofReal_ne_top |>.2 hr
      have hh := dist_triangle ((P r).real E) ((P r).real (E \ Bad N)) t
      linarith only [hh, (hdiff r N).trans_lt ht', hs]
    obtain ⟨R, hR⟩ := eventually_atTop.mp hevent
    exact ⟨R, fun a ha b hb => (dist_triangle _ t _).trans_lt (by
      rw [dist_comm t ((P b).real E)]
      linarith only [hR a ha, hR b hb])⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have hlim : Tendsto (fun r => P r E) atTop (𝓝 (ENNReal.ofReal a)) :=
    (ENNReal.continuous_ofReal.tendsto a |>.comp ha).congr fun r =>
      ENNReal.ofReal_toReal (measure_ne_top (P r) E)
  exact ⟨_, le_of_tendsto' hlim fun _ => prob_le_one, hlim⟩

end Phi44.Proofs.GPPSLimit
