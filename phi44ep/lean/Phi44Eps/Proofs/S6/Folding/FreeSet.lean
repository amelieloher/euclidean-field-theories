module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# The set of the sites that are not connected to a tie (paper, Steps 1 and 3 of Lemma 6.7, lines 1500 and 1515)

An edge is a pair `p = (u,v)`. If `u, v ∈ P`, it is a bond of a layer; every other pair is a tie at `u` and at the mirror image of `v`. For a set `ω` of edges the set
`freeSet P τ ω` is the set `𝒢` of the paper, the sites of `P` whose cluster contains no tie. It is defined as the largest subset of `P` that is isolated from all
edges of `ω`: no bond leaves it, and no tie touches it. So no paths are needed.
-/

@[expose] public section

open Finset

namespace Phi44Eps.Proofs.Fold

variable {V : Type*} [DecidableEq V]

/-- The edge `p` does not connect `U` to anything else: a bond has both ends in `U` or none, and a tie does not touch `U`. -/
def Isolated (P : Finset V) (τ : V → V) (p : V × V) (U : Finset V) : Prop :=
  if p.1 ∈ P ∧ p.2 ∈ P then (p.1 ∈ U ↔ p.2 ∈ U) else p.1 ∉ U ∧ τ p.2 ∉ U

open Classical in
/-- The largest subset of `P` that is isolated from all edges in `ω`. -/
noncomputable def freeSet (P : Finset V) (τ : V → V) (ω : Finset (V × V)) : Finset V :=
  {U ∈ P.powerset | ∀ p ∈ ω, Isolated P τ p U}.biUnion id

variable {P : Finset V} {τ : V → V} {ω ω' : Finset (V × V)} {U Y : Finset V}

theorem isolated_bond {p : V × V} (h : p.1 ∈ P ∧ p.2 ∈ P) : Isolated P τ p U ↔ (p.1 ∈ U ↔ p.2 ∈ U) := by rw [Isolated, ite_eq_left h]

theorem isolated_tie {p : V × V} (h : ¬(p.1 ∈ P ∧ p.2 ∈ P)) : Isolated P τ p U ↔ p.1 ∉ U ∧ τ p.2 ∉ U := by rw [Isolated, ite_eq_right h]

theorem mem_freeSet {x : V} : x ∈ freeSet P τ ω ↔ ∃ U ⊆ P, (∀ p ∈ ω, Isolated P τ p U) ∧ x ∈ U := by
  simp only [freeSet, mem_biUnion, mem_filter, mem_powerset, id, and_assoc]

theorem freeSet_subset : freeSet P τ ω ⊆ P := fun _ hx => by
  obtain ⟨U, hU, -, h⟩ := mem_freeSet.1 hx
  exact hU h

theorem subset_freeSet (hU : U ⊆ P) (h : ∀ p ∈ ω, Isolated P τ p U) : U ⊆ freeSet P τ ω := fun _ hx => mem_freeSet.2 ⟨U, hU, h, hx⟩

theorem isolated_freeSet {p : V × V} (hp : p ∈ ω) : Isolated P τ p (freeSet P τ ω) := by
  by_cases hb : p.1 ∈ P ∧ p.2 ∈ P
  · rw [isolated_bond hb]
    constructor <;> intro hx <;> obtain ⟨U, hU, h, hx⟩ := mem_freeSet.1 hx <;> refine mem_freeSet.2 ⟨U, hU, h, ?_⟩
    · exact ((isolated_bond hb).1 (h p hp)).1 hx
    · exact ((isolated_bond hb).1 (h p hp)).2 hx
  · rw [isolated_tie hb]
    constructor <;> intro hx <;> obtain ⟨U, hU, h, hx⟩ := mem_freeSet.1 hx
    · exact ((isolated_tie hb).1 (h p hp)).1 hx
    · exact ((isolated_tie hb).1 (h p hp)).2 hx

theorem freeSet_anti (h : ω ⊆ ω') : freeSet P τ ω' ⊆ freeSet P τ ω :=
  subset_freeSet freeSet_subset fun _ hp => isolated_freeSet (h hp)

/-- The edges inside `U` do not matter for the event `𝒢 = U`. -/
theorem freeSet_union_eq_iff (hU : U ⊆ P) {ω₁ ω₂ : Finset (V × V)} (h₁ : ω₁ ⊆ U ×ˢ U) :
    freeSet P τ (ω₁ ∪ ω₂) = U ↔ freeSet P τ ω₂ = U := by
  have hin {W : Finset V} (hW : U ⊆ W) : ∀ p ∈ ω₁, Isolated P τ p W := fun p hp => by
    obtain ⟨ha, hb⟩ := mem_product.1 (h₁ hp)
    exact (isolated_bond ⟨hU ha, hU hb⟩).2 (iff_of_true (hW ha) (hW hb))
  constructor <;> intro h
  · have hle : U ⊆ freeSet P τ ω₂ := h ▸ freeSet_anti subset_union_right
    refine Finset.Subset.antisymm ?_ hle
    refine (subset_freeSet freeSet_subset fun p hp => ?_).trans h.subset
    rcases mem_union.1 hp with hp | hp
    · exact hin hle p hp
    · exact isolated_freeSet hp
  · refine Finset.Subset.antisymm ((freeSet_anti subset_union_right).trans h.subset) (subset_freeSet hU fun p hp => ?_)
    rcases mem_union.1 hp with hp | hp
    · exact hin subset_rfl p hp
    · exact h ▸ isolated_freeSet hp

/-- **The last exit from `Y`** (line 1515). If no tie of `ω` touches `Y`, and every bond of `ω` from `Y` to a site outside `Y` leads to a site that is connected to no tie
after the bond is removed, then no site of `Y` is connected to a tie. -/
theorem subset_freeSet_of_exit (hY : Y ⊆ P) (htie : ∀ p ∈ ω, ¬(p.1 ∈ P ∧ p.2 ∈ P) → p.1 ∉ Y ∧ τ p.2 ∉ Y)
    (h₁ : ∀ p ∈ ω, p.1 ∈ Y → p.2 ∈ P \ Y → p.2 ∈ freeSet P τ (ω.erase p))
    (h₂ : ∀ p ∈ ω, p.2 ∈ Y → p.1 ∈ P \ Y → p.1 ∈ freeSet P τ (ω.erase p)) : Y ⊆ freeSet P τ ω := by
  let ω₀ : Finset (V × V) := {p ∈ ω | p.1 ∈ P ∧ p.2 ∈ P → p.1 ∉ Y ∧ p.2 ∉ Y}
  have hY₀ : Y ⊆ freeSet P τ ω₀ := subset_freeSet hY fun p hp => by
    obtain ⟨hp, h⟩ := mem_filter.1 hp
    by_cases hb : p.1 ∈ P ∧ p.2 ∈ P
    · exact (isolated_bond hb).2 (iff_of_false (h hb).1 (h hb).2)
    · exact (isolated_tie hb).2 (htie p hp hb)
  have herase {p : V × V} (hb : p.1 ∈ P ∧ p.2 ∈ P) (h : p.1 ∈ Y ∨ p.2 ∈ Y) : freeSet P τ (ω.erase p) ⊆ freeSet P τ ω₀ :=
    freeSet_anti fun q hq => by
      obtain ⟨hq, h'⟩ := mem_filter.1 hq
      refine mem_erase.2 ⟨?_, hq⟩
      rintro rfl
      exact h.elim (h' hb).1 (h' hb).2
  refine hY₀.trans (subset_freeSet freeSet_subset fun p hp => ?_)
  by_cases hp₀ : p ∈ ω₀
  · exact isolated_freeSet hp₀
  have hb : p.1 ∈ P ∧ p.2 ∈ P := by
    by_contra hb
    exact hp₀ (mem_filter.2 ⟨hp, fun h => absurd h hb⟩)
  rw [isolated_bond hb]
  by_cases ha : p.1 ∈ Y <;> by_cases hc : p.2 ∈ Y
  · exact iff_of_true (hY₀ ha) (hY₀ hc)
  · exact iff_of_true (hY₀ ha) (herase hb (Or.inl ha) (h₁ p hp ha (mem_sdiff.2 ⟨hb.2, hc⟩)))
  · exact iff_of_true (herase hb (Or.inr hc) (h₂ p hp hc (mem_sdiff.2 ⟨hb.1, ha⟩))) (hY₀ hc)
  · exact absurd (mem_filter.2 ⟨hp, fun _ => ⟨ha, hc⟩⟩) hp₀

end Phi44Eps.Proofs.Fold
