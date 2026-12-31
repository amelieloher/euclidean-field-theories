module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Passing uniform prelimit support to a common tangling subsequence -/

open Filter
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSSupport

open GPPS

/-- At fixed multiplicity there are finitely many matrices to consider.
An eventual positive lower bound for each admissible matrix gives the
uniform limit bound in GPPS Proposition 4.1. -/
public theorem uniformLimit {g lam : ℝ} (M : ℕ)
    (h : ∀ s t, Even s → Even t → s + t ≤ M → ∀ p : LocalTangling s t,
      IsAdmissible p → ∃ c : ℝ≥0, 0 < c ∧
        ∀ᶠ N in atTop, (c : ℝ≥0∞) ≤ blockTanglingMass g lam N s t p) :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ ρ : TanglingFamily, IsTanglingLimit g lam ρ →
      ∀ s t, Even s → Even t → s + t ≤ M → ∀ p : LocalTangling s t,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ s t p := by
  classical
  let I := Σ s : Fin (M + 1), Σ t : Fin (M + 1), LocalTangling s t
  have hc (i : I) : ∃ c : ℝ≥0, 0 < c ∧
      (Even i.1.val → Even i.2.1.val → i.1.val + i.2.1.val ≤ M →
        IsAdmissible i.2.2 → ∀ᶠ N in atTop,
          (c : ℝ≥0∞) ≤ blockTanglingMass g lam N _ _ i.2.2) := by
    by_cases hi : Even i.1.val ∧ Even i.2.1.val ∧ i.1.val + i.2.1.val ≤ M ∧ IsAdmissible i.2.2
    · obtain ⟨c, hc, hbound⟩ := h _ _ hi.1 hi.2.1 hi.2.2.1 _ hi.2.2.2
      exact ⟨c, hc, fun _ _ _ _ => hbound⟩
    · exact ⟨1, zero_lt_one, fun hs ht hm hp => (hi ⟨hs, ht, hm, hp⟩).elim⟩
  choose c hc hbound using hc
  have hI : (Finset.univ : Finset I).Nonempty :=
    ⟨⟨⟨0, Nat.zero_lt_succ M⟩, ⟨0, Nat.zero_lt_succ M⟩, fun _ _ => false⟩,
      Finset.mem_univ _⟩
  let κ := Finset.univ.inf' hI c
  refine ⟨κ, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff hI).mpr fun i _ => hc i
  · intro ρ hρ s t hs ht hm p hp
    obtain ⟨seq, hseq, hlim⟩ := hρ
    let i : I := ⟨⟨s, by omega⟩, ⟨t, by omega⟩, p⟩
    have hκ : κ ≤ c i := Finset.inf'_le c (Finset.mem_univ i)
    have hpre := hseq.tendsto_atTop.eventually (hbound i hs ht hm hp)
    exact ge_of_tendsto ((hlim s t hs ht).2.2.2 p) (hpre.mono fun _ hk =>
      (ENNReal.coe_le_coe.mpr hκ).trans hk)

end Phi44.Proofs.GPPSSupport
