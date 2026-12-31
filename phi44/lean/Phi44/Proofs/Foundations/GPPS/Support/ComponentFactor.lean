module

public import Phi44.Proofs.Foundations.GPPS.Support.ComponentGlue
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.Preimage

/-! # The sum over an explored component and its complement

This is the unnormalized factorization behind GPPS Lemma 4.6, equation
(4.1). The event on the unexplored currents is expressed as a nonnegative
test of their two restrictions.
-/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def complementEmbedding {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) :
    Fin (Fintype.card V - A.card) ↪ V :=
  (finCongr (Finset.card_compl A).symm).toEmbedding.trans (blockEmbedding Aᶜ)

noncomputable def componentEventMass {V : Type} [Fintype V] [DecidableEq V] (A : Finset V)
    (x : V) (S T : Finset V) (K : Edge V → ℝ≥0)
    (F : CurrentPair (Fin (Fintype.card V - A.card)) → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  let f := complementEmbedding A
  exact ∑' q : CurrentPair V, if component (q.1 + q.2) x = A then
    pairWeight S T K q * F (restrictPair f q) else 0

theorem mem_range_complementEmbedding {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (x : V) :
    x ∈ Set.range (complementEmbedding A) ↔ x ∉ A := by
  rw [← Finset.mem_compl, ← mem_range_blockEmbedding]
  rcases Finset.card_compl A with h
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Fin.cast h.symm i, hi⟩
  · rintro ⟨i, hi⟩
    use Fin.cast h i
    simpa [complementEmbedding] using hi

private noncomputable def component_split {V W Z : Type} [Fintype V] [Fintype W] [DecidableEq V]
    (A : Finset V) (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∉ A) (x : W) :
    ({q : CurrentPair W // ∀ y, IsingConnected Finset.univ (q.1 + q.2) x y} × CurrentPair Z) ≃
      {q : CurrentPair V // component (q.1 + q.2) (e x) = A} := by
  let hf' (v : V) : v ∈ Set.range f ↔ v ∈ Aᶜ := (hf v).trans Finset.mem_compl.symm
  let he' (v : V) : v ∈ Set.range e ↔ v ∉ Aᶜ := (he v).trans (by simp)
  have hback (q : {q : CurrentPair V // component (q.1 + q.2) (e x) = A}) :
      gluePair e f (restrictPair e q.val) (restrictPair f q.val) = q.val := by
    apply glue_restrictPair A e f he hf'
    intro a ha b hb
    exact component_noCross_parts q.val.1 q.val.2 (e x) a (q.property.symm ▸ ha) b
      (q.property.symm ▸ hb)
  refine
    { toFun := fun q => ⟨gluePair e f q.1.val q.2,
        (gluePair_component A e f he hf _ _ x).mpr q.1.property⟩
      invFun := fun q => ⟨⟨restrictPair e q.val, (gluePair_component A e f he hf _ _ x).mp
        (by rw [hback q]; exact q.property)⟩, restrictPair f q.val⟩
      left_inv := ?_
      right_inv := fun q => Subtype.ext (hback q) }
  intro q
  exact Prod.ext (Subtype.ext (restrict_gluePair A e f he hf q.1.val q.2))
    ((congrArg (restrictPair f) (gluePair_flip e f q.1.val q.2)).symm.trans
      (restrict_gluePair Aᶜ f e hf' he' q.2 q.1.val))

/-- The factor on the explored side only uses the two source sets inside
the component. The factor on the complement includes the arbitrary test. -/
theorem sum_component_factor {V W Z : Type} [Fintype V] [Fintype W] [Fintype Z]
    [DecidableEq V] (A : Finset V) (e : W ↪ V) (f : Z ↪ V)
    (he : ∀ x, x ∈ Set.range e ↔ x ∈ A) (hf : ∀ x, x ∈ Set.range f ↔ x ∉ A) (x : W)
    (S T : Finset V) (K : Edge V → ℝ≥0) (F : CurrentPair Z → ℝ≥0∞) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (∑' q : CurrentPair V, if component (q.1 + q.2) (e x) = A then
        pairWeight S T K q * F (restrictPair f q) else 0) =
      (∑' q : {q : CurrentPair W // ∀ y, IsingConnected Finset.univ (q.1 + q.2) x y},
        pairWeight (S.preimage e e.injective.injOn) (T.preimage e e.injective.injOn)
          (fun b => K (b.map e)) q.val) *
      (∑' r : CurrentPair Z,
        pairWeight (S.preimage f f.injective.injOn) (T.preimage f f.injective.injOn)
          (fun b => K (b.map f)) r * F r) := by
  classical
  let X := {q : CurrentPair W // ∀ y, IsingConnected Finset.univ (q.1 + q.2) x y}
  let Y : Set (CurrentPair V) := {q | component (q.1 + q.2) (e x) = A}
  let w (q : CurrentPair V) := pairWeight S T K q * F (restrictPair f q)
  let a (q : X) := pairWeight (S.preimage e e.injective.injOn) (T.preimage e e.injective.injOn)
    (fun b => K (b.map e)) q.val
  let b (r : CurrentPair Z) := pairWeight (S.preimage f f.injective.injOn)
    (T.preimage f f.injective.injOn) (fun b => K (b.map f)) r * F r
  let E : X × CurrentPair Z ≃ Y := component_split A e f he hf x
  change (∑' q : CurrentPair V, Y.indicator w q) = (∑' q, a q) * ∑' r, b r
  rw [← tsum_subtype, ← E.tsum_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro q
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro r
  have hf' (v : V) : v ∈ Set.range f ↔ v ∈ Aᶜ := (hf v).trans Finset.mem_compl.symm
  have he' (v : V) : v ∈ Set.range e ↔ v ∉ Aᶜ := (he v).trans (by simp)
  change pairWeight S T K (gluePair e f q.val r) * F (restrictPair f (gluePair e f q.val r)) = _
  rw [gluePair_weight A e f he hf', ← gluePair_flip e f q.val r,
    restrict_gluePair Aᶜ f e hf' he']
  dsimp only [a, b]
  rw [mul_assoc]

end Phi44.Proofs.GPPSSupport
