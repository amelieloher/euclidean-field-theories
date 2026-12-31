module

public import SigmaModel.Statements.Stiff.ClockParts
import SigmaModel.Proofs.Stiff.Assembled.ObservationMatchedEnergy
import SigmaModel.Proofs.Stiff.BlockFineMatch.Proof
import SigmaModel.Proofs.Stiff.BlockIncrement.Proof
import SigmaModel.Proofs.Stiff.ClockSystems.MatchedEnergyMono
import SigmaModel.Proofs.Stiff.MatchRestriction.Proof

/-!
# ClockSystems, the matched energies e.hist.mixed (P2:L1976–1980, L2452–2457)

`ObservationMatchedEnergy` gives one constant for all pairs of grids at the rate one; it lies
below the common constants of the moves, and its threshold is below the margin of the rules.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.ClockSystems

variable {d : ℕ}

/-- The matched energies between the systems of any two grids, at the constants of the moves. -/
theorem exists_energetic (hd : 2 ≤ d) (r : ClockRules d) (hs : r.Sizes) (ht : r.LocalTests) :
    ForMoves fun radius C Q cDrop cPath =>
      ∀ b : ℝ, 1 ≤ b → ∀ (cm : PassProfile (1/4) (1/2)) (same : Bool)
        (a a' : ObservationMoveInput (d+1)), a.g.Legal → a'.g.Legal → a.g.L = r.L →
        a'.g.L = r.L → (same = true → a.g.fine = a'.g.fine) →
        (same = false → a.g.fine ≤ a'.g.fine ∧ a'.g.remainder = 0) →
        IncrementMatch same r.t.τ 1 r.η r.s₀ a.I.U a'.I.U →
        ∀ (T : TrialSystem a) (T' : TrialSystem a'),
          (r.withMoves radius C Q cDrop cPath).Energetic cm b same T T' := by
  have hn : 3 ≤ d+1 := by omega
  have hL : 10 ≤ r.L := by have := hs.side.1; omega
  have hLη : 8 ≤ (r.L : ℝ) * r.η :=
    hs.side.2.2.trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg _))
  obtain ⟨CM, hCM, hmatch⟩ := ObservationMatchedEnergy.proof_of MatchRestriction.proof
    (BlockIncrement.proof_of BlockFineMatch.proof) (d+1) hn r.φ hs.bump r.η hs.increment
    r.L hL hLη r.t ht.valid r.s₀ hs.margin.1
  refine ⟨0, max CM 1, 0, 1, le_max_right _ _, one_pos, ?_⟩
  intro radius _ C hC Q _ cDrop cPath _ _ _ _ b hb cm same a a' hg hg' hgL hgL' hsame hother
    hinc T T' A A' l m hm p hp
  have hmargin : 4+2*((r.s₀+r.L-1)/r.L) ≤ r.s₀ := by
    have hbig := hs.side.1
    have hsq := hs.margin.1
    have hLs : r.L ≤ r.s₀ := (Nat.le_self_pow two_ne_zero r.L).trans hsq
    have hq : (r.s₀+r.L-1)/r.L * r.L ≤ r.s₀+r.L-1 := Nat.div_mul_le_self _ _
    have h10 : (r.s₀+r.L-1)/r.L * 10 ≤ (r.s₀+r.L-1)/r.L * r.L :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hCM₀ : CM ≤ C := (le_max_left _ _).trans hC
  have h := hmatch a a' hg hg' hgL hgL' same hsame hother hinc cm b hb T.base T'.base
    T.equiv T'.equiv T.budget T.cap T'.budget T'.cap A A' l m hm p hp
  exact matchedEnergy_mono h hb hCM₀ (hCM.le.trans hCM₀) (Nat.zero_le _) hmargin

end SigmaModel.ClockSystems
