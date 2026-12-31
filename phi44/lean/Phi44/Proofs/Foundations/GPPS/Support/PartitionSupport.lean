module

public import Phi44.Proofs.Foundations.GPPS.Support.GluingClasses
public import Phi44.Proofs.Foundations.GPPS.Support.CompactComparison
import Phi44.Proofs.Foundations.GPPS.Support.MergeEstimate
import Phi44.Proofs.Foundations.GPPS.Support.PairingInduction
import Phi44.Proofs.Foundations.GPPS.Support.PartitionRefinement

/-! # Support of every even marked partition in the single-source-set law -/

open Filter
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem even_partition_lower (hSwitch : GPPSIsingSwitching.Stmt)
    (hMom : GPPSBlockMoments.Stmt) {g lam : ℝ} (hg : 0 < g) {α : Type} [Fintype α]
    {r c : α → α → Prop} (hr : Equivalence r) (hc : Equivalence c)
    (hcr : ∀ a b, c a b → r a b) {k : ℕ} (hk : Fintype.card α = 2 * k)
    (hEven : ∀ i : α, (by classical exact Even ((Finset.univ : Finset α).filter (c i)).card)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ e : α ↪ Fin N,
      let S := markedVertices e
      ENNReal.ofReal ε * (blockMass g lam N S * blockMass g lam N ∅) ≤
        doubleEventMass g lam N S ∅ (realizesClasses e r) := by
  classical
  obtain ⟨p, hp⟩ := exists_pair_enumeration hc hEven hk
  let s (a b : α) := (p.symm a).1 = (p.symm b).1
  have hs : Equivalence s := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  have hsub (a b : α) (h : s a b) : r a b := by
    apply hcr a b
    obtain ⟨⟨i, c⟩, rfl⟩ := p.surjective a
    obtain ⟨⟨j, c'⟩, rfl⟩ := p.surjective b
    change (p.symm (p (i, c))).1 = (p.symm (p (j, c'))).1 at h
    simp only [Equiv.symm_apply_apply] at h
    subst j
    cases c <;> cases c'
    · exact hc.refl _
    · exact hp i
    · exact hc.symm (hp i)
    · exact hc.refl _
  let P (s : α → α → Prop) := ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ e : α ↪ Fin N,
    let S := markedVertices e
    ENNReal.ofReal ε * (blockMass g lam N S * blockMass g lam N ∅) ≤
      doubleEventMass g lam N S ∅ (realizesClasses e s)
  have hstart : P s := by
    obtain ⟨ε, hε, hN⟩ := prescribed_pairs_lower hSwitch hMom hg k lam
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hN] with N hN e
    let e' := p.toEmbedding.trans e
    have hm : pairMarkSet e' = markedVertices e := by
      ext z
      rw [mem_pairMarkSet, mem_markedVertices]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨p a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨p.symm a, by simp [e']⟩
    have hEvents : prescribedPairs e' = realizesClasses e s := by
      funext q
      apply propext
      constructor
      · intro h a b
        simpa [e', s] using h (p.symm a) (p.symm b)
      · intro h a b
        simpa [e', s] using h (p a) (p b)
    simpa only [hm, hEvents] using hN e'
  apply partition_from_merges hr P _ hs hsub hstart
  intro t ht hP i j hn _
  have hk0 : k ≠ 0 := by
    intro hz
    have hcard : Fintype.card α = 0 := by rw [hk, hz, mul_zero]
    exact (Fintype.card_pos_iff.mpr ⟨i⟩).ne' hcard
  have hk' : Fintype.card α = 2 * (k - 1) + 2 := by omega
  obtain ⟨ε, hε, hPre⟩ := hP
  obtain ⟨b, hb, hB⟩ := merge_classes_lower (lam := lam) hMom hg hε (k - 1) hk' ht hn
  refine ⟨b, hb, ?_⟩
  filter_upwards [hPre, hB] with N hPre hB e
  exact hB e (hPre e)

end Phi44.Proofs.GPPSSupport
