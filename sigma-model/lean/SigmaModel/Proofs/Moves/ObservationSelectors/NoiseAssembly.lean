module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Mixture
public import SigmaModel.Proofs.Ends.Square

/-!
# Noise candidates in CompactObservationSelectors
P2:L1708–1720, L1746–1754.

A noise candidate fixes the fine field. Its uniform bounds and descent estimates
suffice for the common mixture, with the smaller shared descent constants.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {d : Tests} {p : Bounds}
variable {N : MoveRule g.X g.Y g.Y g.index id n} {Y : g.Y}

/-- Insert a pure noise move into the observation-stage candidate family. -/
theorem noise_isCandidate {B c : ℝ} (hB : 1 ≤ B) (hpB : B ≤ p.B) (hb : 1 ≤ p.b)
    (hc : p.c₀ ≤ c) (hcp : p.cpath ≤ c)
    (hN : N.IsCandidate B Y 0 0) (hpaths : N.PathMaps B)
    (hkind : ∀ m, N.kind m = .noise) (hfix : ∀ m t r, (N.path m t r).1 = r.1)
    (hnoise : g.NoiseMoves φ d N p.cnoise true) (U : Config g.X n → ℝ)
    (hdesc : N.Descends (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} c)
    (hpath : N.PathDescent (g.Aincoming φ d U) {r | r.1 ∈ chart d.τ} p.b B c) :
    Candidate φ d U p N := by
  obtain ⟨hsel, hlocal, hblock, hrot, hmaps, hw, _, _, _⟩ := hN
  refine ⟨hsel, hlocal, hblock, hrot, hmaps.mono (by linarith) hpB,
    weightBounds_one_mono hb hB hpB hw, ?_, ?_, ?_, ?_, ?_, hnoise, ?_⟩
  · intro r z hz hr
    obtain ⟨h₁, h₂, h₃⟩ := hdesc r z hz hr
    exact ⟨h₁, h₂, h₃.trans (neg_le_neg hc)⟩
  · intro r z _ e
    have hf : (N.map z r).1 = r.1 := by rw [← (hpaths.1 z r).2, hfix]
    exact Or.inl ⟨congrFun hf.symm _, congrFun hf.symm _⟩
  · refine ⟨hpaths.1, ?_, hpaths.2.2.1, ?_⟩
    · intro z t ht ht'
      obtain ⟨f, h, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hpaths.2.1 z t ht ht'
      exact ⟨f, h, h₁, h₂, h₃, h₄, h₅, fun r => (h₆ r).trans hpB⟩
    · intro z r s t hs hs' ht ht' x
      exact (hpaths.2.2.2 z r s t hs hs' ht ht' x).trans
        (mul_le_mul_of_nonneg_right hpB (abs_nonneg _))
  · intro r z hz hr t ht ht'
    obtain ⟨h₁, h₂⟩ := hpath r z hz hr t ht ht'
    refine ⟨h₁, h₂.trans (sub_le_sub ?_ ?_)⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpB (Real.rpow_nonneg (by linarith) _)) ht
    · exact mul_le_mul_of_nonneg_right hcp (sq_nonneg _)
  · intro r z _ _ hz
    exact (hz (hkind z)).elim
  · intro z
    rw [hkind]
    exact fun e => MoveKind.noConfusion e

end
end SigmaModel.CompactObservationSelectors
