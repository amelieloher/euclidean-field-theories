module

public import Phi44Eps.Statements.S6.SignStatements
import Phi44Eps.Proofs.S6.TwoCurrents.Outside
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Sums

/-!
# Two currents (paper, Lemma 6.4, `l.bubble.currents`, lines 1214–1247)

The identities for sums over pairs of currents of `TwoCurrents/Sums.lean`, divided by `𝒵²`. For (e.bubble.two) one uses `x² ≥ 2Gx - G²` with `x = G^𝒞(w,w')`.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs

open _root_.Phi44Eps.Proofs.TwoCurrents

/-- **Lemma 6.4, Two currents** (`l.bubble.currents`, line 1214). -/
theorem twoCurrents : Phi44Eps.TwoCurrents.Stmt := by
  classical
  intro V _ _ J hF
  have hJ := hF.1
  have hZ : 0 < currentPartition J := currentPartition_pos hJ
  have hZ0 := hZ.ne'
  refine ⟨⟨summable_currentSum hJ ∅, hZ⟩, fun u v => ⟨fun F hF => summable_pairTerm hJ _ _ hF, ?_, fun w w' => ?_⟩⟩
  · rw [currentBracket_eq, pairSum_const hJ, signTwoPoint_eq hJ, ← currentPartition_eq]
    field_simp
  have hoff := bounded_off J u w w'
  have h4 := sum_four hJ u v w w'
  set Y := pairSum J (oddSites ![u, v]) ∅ fun k k' => signTwoPointOff J ((k + k').cluster u) w w' with hY
  refine ⟨?_, ?_, ?_⟩
  · rw [currentBracket_eq, signTwoPoint_eq hJ, signTwoPoint_eq hJ]
    have := sum_mem hJ u v w
    rw [show pairSum J (oddSites ![u, v]) ∅ (fun k k' => if w ∈ (k + k').cluster u then 1 else 0) = _ from by convert this]
    field_simp
  · rw [currentBracket_eq, pairSum_sub hJ _ _ ⟨_, fun _ _ => le_rfl⟩ hoff, pairSum_const hJ, ← hY, cumulant_signs hJ, ← currentPartition_eq]
    simp only [signTwoPoint_eq hJ]
    field_simp
    linear_combination -h4
  · have hsq : ∃ C, ∀ k k' : Current V, |signTwoPointOff J ((k + k').cluster u) w w' ^ 2| ≤ C :=
      bounded_of_finite (fun U => signTwoPointOff J U w w' ^ 2) fun k k' : Current V => (k + k').cluster u
    have hlin : ∃ C, ∀ k k' : Current V, |2 * signTwoPoint J w w' * signTwoPointOff J ((k + k').cluster u) w w'| ≤ C :=
      bounded_of_finite (fun U => 2 * signTwoPoint J w w' * signTwoPointOff J U w w') fun k k' : Current V => (k + k').cluster u
    have hconst : ∃ C, ∀ _ _ : Current V, |signTwoPoint J w w' ^ 2| ≤ C := ⟨_, fun _ _ => le_rfl⟩
    have hdiff : ∃ C, ∀ k k' : Current V, |2 * signTwoPoint J w w' * signTwoPointOff J ((k + k').cluster u) w w' - signTwoPoint J w w' ^ 2| ≤ C :=
      bounded_of_finite (fun U => 2 * signTwoPoint J w w' * signTwoPointOff J U w w' - signTwoPoint J w w' ^ 2) fun k k' : Current V => (k + k').cluster u
    have hmono := pairSum_mono hF (oddSites ![u, v]) ∅ hdiff hsq fun k k' => by
      linarith [sq_nonneg (signTwoPointOff J ((k + k').cluster u) w w' - signTwoPoint J w w')]
    rw [pairSum_sub hJ _ _ hlin hconst, pairSum_mul_left, pairSum_const hJ, ← hY, ← currentPartition_eq] at hmono
    have hmm := sum_mem_mem hJ u v w w'
    rw [currentBracket_eq, show pairSum J (oddSites ![u, v]) ∅
      (fun k k' => if w ∈ (k + k').cluster u ∧ w' ∈ (k + k').cluster u then 1 else 0) = _ from by convert hmm]
    rw [inv_mul_le_iff₀ (by positivity)]
    have hG : signTwoPoint J w w' * currentPartition J = currentSum J (oddSites ![w, w']) := by rw [signTwoPoint_eq hJ, div_mul_cancel₀ _ hZ0]
    have h₁ : signTwoPoint J u w * currentPartition J = currentSum J (oddSites ![u, w]) := by rw [signTwoPoint_eq hJ, div_mul_cancel₀ _ hZ0]
    have h₂ : signTwoPoint J w' v * currentPartition J = currentSum J (oddSites ![v, w']) := by
      rw [signTwoPoint_eq hJ, div_mul_cancel₀ _ hZ0, oddSites_comm]
    have h₃ : signTwoPoint J u w' * currentPartition J = currentSum J (oddSites ![u, w']) := by rw [signTwoPoint_eq hJ, div_mul_cancel₀ _ hZ0]
    have h₄ : signTwoPoint J w v * currentPartition J = currentSum J (oddSites ![v, w]) := by
      rw [signTwoPoint_eq hJ, div_mul_cancel₀ _ hZ0, oddSites_comm]
    rw [← hG, ← h₁, ← h₂, ← h₃, ← h₄] at h4
    rw [← hG]
    refine (sub_le_sub_left hmono _).trans (le_of_eq ?_)
    linear_combination signTwoPoint J w w' * h4

end Phi44Eps.Proofs
