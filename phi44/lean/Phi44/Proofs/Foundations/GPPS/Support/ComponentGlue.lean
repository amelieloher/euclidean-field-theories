module

public import Phi44.Proofs.Foundations.GPPS.Support.Separated
public import Phi44.Proofs.Foundations.GPPS.Support.Explore

/-! # Gluing the pieces of a double current across an explored cut

An exploration in the sum of the two currents supplies a cut respected by
both currents. The double current can be reconstructed by joining its two
restrictions, each with its own local vertex labels.
-/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

abbrev CurrentPair (V : Type) := Current V × Current V

noncomputable def restrictPair {V W : Type} (e : W ↪ V) (q : CurrentPair V) : CurrentPair W :=
  (restrictCurrent e q.1, restrictCurrent e q.2)

noncomputable def gluePair {V W Z : Type} (e : W ↪ V) (f : Z ↪ V)
    (q : CurrentPair W) (r : CurrentPair Z) : CurrentPair V :=
  (extendCurrent e q.1 + extendCurrent f r.1, extendCurrent e q.2 + extendCurrent f r.2)

noncomputable def pairWeight {V : Type} [Fintype V] (S T : Finset V) (K : Edge V → ℝ≥0)
    (q : CurrentPair V) : ℝ≥0∞ :=
  isingWeight Finset.univ S K q.1 * isingWeight Finset.univ T K q.2

theorem restrict_gluePair {V W Z : Type} (A : Finset V) (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∉ A)
    (q : CurrentPair W) (r : CurrentPair Z) : restrictPair e (gluePair e f q r) = q := by
  have hh (n : Current W) (m : Current Z) :
      restrictCurrent e (extendCurrent e n + extendCurrent f m) = n := by
    apply extendCurrent_injective e
    rw [extend_restrict_eq_cut A e he, cut_glue A e f he hf]
  exact Prod.ext (hh q.1 r.1) (hh q.2 r.2)

theorem gluePair_flip {V W Z : Type} (e : W ↪ V) (f : Z ↪ V)
    (q : CurrentPair W) (r : CurrentPair Z) : gluePair f e r q = gluePair e f q r :=
  Prod.ext (add_comm _ _) (add_comm _ _)

theorem glue_restrictPair {V W Z : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∈ Aᶜ)
    (q : CurrentPair V)
    (hcut : ∀ x ∈ A, ∀ y ∉ A, q.1 s(x, y) = 0 ∧ q.2 s(x, y) = 0) :
    gluePair e f (restrictPair e q) (restrictPair f q) = q := by
  have hh (n : Current V) (hn : ∀ x ∈ A, ∀ y ∉ A, n s(x, y) = 0) :
      extendCurrent e (restrictCurrent e n) + extendCurrent f (restrictCurrent f n) = n := by
    rw [extend_restrict_eq_cut A e he, extend_restrict_eq_cut Aᶜ f hf]
    exact cutCurrent_parts A n hn
  exact Prod.ext (hh _ fun x hx y hy => (hcut x hx y hy).1)
    (hh _ fun x hx y hy => (hcut x hx y hy).2)

private theorem gluePair_sum {V W Z : Type} (e : W ↪ V) (f : Z ↪ V)
    (q : CurrentPair W) (r : CurrentPair Z) :
    (gluePair e f q r).1 + (gluePair e f q r).2 =
      extendCurrent e (q.1 + q.2) + extendCurrent f (r.1 + r.2) := by
  simp only [gluePair, extendCurrent_add]
  ac_rfl

theorem gluePair_connected {V W Z : Type} [Fintype V] [Fintype W]
    (A : Finset V) (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∉ A)
    (q : CurrentPair W) (r : CurrentPair Z) (x y : W) :
    IsingConnected Finset.univ ((gluePair e f q r).1 + (gluePair e f q r).2) (e x) (e y) ↔
      IsingConnected Finset.univ (q.1 + q.2) x y := by
  rw [gluePair_sum]
  exact glue_connected A e f he hf _ _ x y

theorem gluePair_noCross_connected {V W Z : Type} [Fintype V] (A : Finset V)
    (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∉ A)
    (q : CurrentPair W) (r : CurrentPair Z) {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    ¬ IsingConnected Finset.univ ((gluePair e f q r).1 + (gluePair e f q r).2) x y := by
  rw [gluePair_sum]
  exact fun h => hy ((noCross_connected (glue_noCross A e f he hf _ _) hx h).1)

theorem gluePair_component {V W Z : Type} [Fintype V] [Fintype W]
    (A : Finset V) (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∉ A)
    (q : CurrentPair W) (r : CurrentPair Z) (x : W) :
    component ((gluePair e f q r).1 + (gluePair e f q r).2) (e x) = A ↔
      ∀ y : W, IsingConnected Finset.univ (q.1 + q.2) x y := by
  have hx : e x ∈ A := (he _).mp ⟨x, rfl⟩
  constructor
  · intro h y
    have hy : e y ∈ component ((gluePair e f q r).1 + (gluePair e f q r).2) (e x) :=
      h.symm ▸ (he _).mp ⟨y, rfl⟩
    exact (gluePair_connected A e f he hf q r x y).mp (mem_component.mp hy)
  · intro h
    ext y
    constructor
    · intro hy
      by_contra hy'
      exact gluePair_noCross_connected A e f he hf q r hx hy' (mem_component.mp hy)
    · intro hy
      obtain ⟨z, rfl⟩ := (he y).mpr hy
      exact mem_component.mpr ((gluePair_connected A e f he hf q r x z).mpr (h z))

theorem gluePair_weight {V W Z : Type} [Fintype V] [Fintype W] [Fintype Z] [DecidableEq V]
    (A : Finset V) (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∈ Aᶜ)
    (S T : Finset V) (K : Edge V → ℝ≥0) (q : CurrentPair W) (r : CurrentPair Z) :
    pairWeight S T K (gluePair e f q r) =
      pairWeight (S.preimage e e.injective.injOn) (T.preimage e e.injective.injOn)
        (fun b => K (b.map e)) q *
      pairWeight (S.preimage f f.injective.injOn) (T.preimage f f.injective.injOn)
        (fun b => K (b.map f)) r := by
  have hf' x : x ∈ Set.range f ↔ x ∉ A := (hf x).trans Finset.mem_compl
  have he' x : x ∈ Set.range e ↔ x ∉ Aᶜ := (he x).trans (by simp)
  have hw (S' : Finset V) (n : Current W) (m : Current Z) :
      isingWeight Finset.univ S' K (extendCurrent e n + extendCurrent f m) =
        isingWeight Finset.univ (S'.preimage e e.injective.injOn) (fun b => K (b.map e)) n *
        isingWeight Finset.univ (S'.preimage f f.injective.injOn) (fun b => K (b.map f)) m := by
    rw [isingWeight_cut A S' K _ (glue_noCross A e f he hf' n m),
      cut_glue A e f he hf' n m, add_comm (extendCurrent e n),
      cut_glue Aᶜ f e hf he' m n,
      ← preimage_map_eq_inter A S' e he, ← preimage_map_eq_inter Aᶜ S' f hf,
      extendCurrent_weight, extendCurrent_weight]
  simp only [pairWeight, gluePair, hw]
  ac_rfl

end Phi44.Proofs.GPPSSupport
