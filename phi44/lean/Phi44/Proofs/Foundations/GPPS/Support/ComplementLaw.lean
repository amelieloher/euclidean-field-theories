module

public import Phi44.Proofs.Foundations.GPPS.Support.ComponentFactor
public import Phi44.Proofs.Foundations.GPPS.Support.Restriction
import Mathlib.Data.Finset.Preimage
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The complement law after exploring a component

GPPS Lemma 4.6, equation (4.1), divides the component factorization by
the appropriate sourced and sourceless partition sums. The
cross-multiplied identity also holds before checking positivity.
-/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def complementMarkSet {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) : Finset (Fin (Fintype.card V - A.card)) :=
  S.preimage (complementEmbedding A) (complementEmbedding A).injective.injOn

noncomputable def testedPairMass {V : Type} [Fintype V] (S T : Finset V) (K : Edge V → ℝ≥0)
    (F : CurrentPair V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' q, pairWeight S T K q * F q

theorem testedPairMass_one {V : Type} [Fintype V] (S T : Finset V) (K : Edge V → ℝ≥0) :
    testedPairMass S T K (fun _ => 1) =
      (∑' (n : Current V), isingWeight Finset.univ S K n) *
        ∑' (m : Current V), isingWeight Finset.univ T K m := by
  unfold testedPairMass
  simp only [pairWeight, mul_one, ENNReal.tsum_prod', ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right]

theorem complementMarkSet_card {V : Type} [Fintype V] [DecidableEq V] (A S : Finset V) :
    (complementMarkSet A S).card = (S \ A).card := by
  have he x : x ∈ Set.range (complementEmbedding A) ↔ x ∈ Aᶜ :=
    (mem_range_complementEmbedding A x).trans Finset.mem_compl.symm
  have hm := preimage_map_eq_inter Aᶜ S (complementEmbedding A) he
  rw [← Finset.card_map (f := complementEmbedding A) (s := complementMarkSet A S)]
  change (Finset.map _ (S.preimage _ _)).card = _
  rw [hm]
  congr 1
  ext x
  simp

/-- This form of (4.1) makes each factor an unnormalized mass. The
sourceless complement partition sum appears once for each current. -/
theorem component_complement_mul {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) {x : V} (hx : x ∈ A) (K : Edge V → ℝ≥0)
    (F : CurrentPair (Fin (Fintype.card V - A.card)) → ℝ≥0∞) :
    let K' : Edge (Fin (Fintype.card V - A.card)) → ℝ≥0 :=
      fun b => K (b.map (complementEmbedding A))
    componentEventMass A x S ∅ K F * testedPairMass ∅ ∅ K' (fun _ => 1) =
      componentEventMass A x (S ∩ A) ∅ K (fun _ => 1) *
        testedPairMass (complementMarkSet A S) ∅ K' F := by
  classical
  let e := blockEmbedding A
  let f := complementEmbedding A
  have he v : v ∈ Set.range e ↔ v ∈ A := mem_range_blockEmbedding A
  have hf v : v ∈ Set.range f ↔ v ∉ A := mem_range_complementEmbedding A v
  obtain ⟨i, rfl⟩ := (he x).mpr hx
  have hi : (S ∩ A).preimage e e.injective.injOn = S.preimage e e.injective.injOn := by
    ext v
    simp only [Finset.mem_preimage, Finset.mem_inter,
      (he (e v)).mp (show e v ∈ Set.range e from ⟨v, rfl⟩), and_true]
  have ho : (S ∩ A).preimage f f.injective.injOn = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (hf (f v)).mp ⟨v, rfl⟩ (Finset.mem_inter.mp (Finset.mem_preimage.mp hv)).2
  have h₁ := sum_component_factor A e f he hf i S ∅ K F
  have h₂ := sum_component_factor A e f he hf i (S ∩ A) ∅ K (fun _ => 1)
  simp only [Finset.preimage_empty, hi, ho] at h₁ h₂
  have hu (B : Finset V) (G : CurrentPair (Fin (Fintype.card V - A.card)) → ℝ≥0∞) :
      componentEventMass A (e i) B ∅ K G =
        ∑' q : CurrentPair V, @ite ℝ≥0∞ (component (q.1 + q.2) (e i) = A)
          (Classical.propDecidable _) (pairWeight B ∅ K q * G (restrictPair f q)) 0 := by
    unfold componentEventMass
    apply tsum_congr
    intro q
    by_cases h : component (q.1 + q.2) (e i) = A <;>
      simp only [h, ite_true, ite_false, f]
  rw [hu, hu, h₁, h₂]
  dsimp only [complementMarkSet, testedPairMass]
  change _ * (∑' r, pairWeight ∅ ∅ (fun b => K (b.map f)) r * 1) =
    _ * (∑' r, pairWeight (S.preimage f f.injective.injOn) ∅ (fun b => K (b.map f)) r * F r)

  ac_rfl

theorem complementCoupling_eq {g : ℝ} (hg : 0 < g) (lam : ℝ) {N : ℕ}
    (A : Finset (Fin N)) (h : 0 < Fintype.card (Fin N) - A.card) :
    let m := Fintype.card (Fin N) - A.card
    (fun b => blockCoupling g lam N (b.map (complementEmbedding A))) =
      blockCoupling g (restrictedMass g lam N m) m := by
  dsimp only
  funext b
  simp only [blockCoupling, Sym2.isDiag_map (complementEmbedding A).injective,
    exchange_restrictedMass hg lam N _ h]

end Phi44.Proofs.GPPSSupport
