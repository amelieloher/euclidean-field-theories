module

public import SigmaModel.Defs.Ends.Selection
public import SigmaModel.Defs.Moves.Candidates

/-!
# u.cpt.local-drop-test, u.cpt.mark-mass (n=3, P2:L1684–1758)
The smoothed tests of the replacements and the rule of one square with a given weight.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.Compact

noncomputable section

/-- A weight that reads the old field on ball y D and the new field on ball y r only. The new
field agrees with the old one off ball y r, so nothing else is needed. P2:L1724–1758. -/
def SquareWeight {N : ℕ} [NeZero N] (w : Config (Site N N ⊕ Site N N) 3 → ℝ)
    (y : Site N N) (r D : ℕ) (B : ℕ → ℝ) : Prop :=
  (∀ z, 0 ≤ w z ∧ w z ≤ 1) ∧
  (∀ z z' : Config (Site N N ⊕ Site N N) 3, (∀ x ∈ ball y D, z (.inl x) = z' (.inl x)) →
    (∀ x ∈ ball y r, z (.inr x) = z' (.inr x)) → w z = w z') ∧
  (∀ (a : Amb 3 ≃ₗᵢ[ℝ] Amb 3) z, w (rotConfig a z) = w z) ∧
  ∀ m, smoothBound w m (B m)

/-- The replacements of P2:L1656–1684 which must have full weight. The first index tells
whether the balance or the ordinary tests are used. -/
def ReplacementAccepted {N : ℕ} [NeZero N] (d : Tests) (U : Config (Site N N) 3 → ℝ)
    (Cw dstar : ℝ) (Dsw : ℕ) (high : Bool) (y : Site N N) (r : ℕ)
    (q q' : Config (Site N N) 3) : Prop :=
  Ecut d.rate q ≤ 6 * d.T ∧ (∀ z ∉ ball y r, q' z = q z) ∧
  (∀ e, chord q' e ≤ d.τ / 16) ∧ spinEnergy d U q' - spinEnergy d U q ≤ -d.δ ^ 20 ∧
  if high then r < 3 * ⌊1 / d.rate⌋₊ ∧ replacementBalance q q' (ball y r) ≤ -2 * dstar
  else OrdinaryReplacementTest d Cw (d.T / 8) q q' (ball y r) ∧
    ∀ x, siteDist x y ≤ Dsw → d.Ezero q x ≤ (3.2 : ℝ) * d.T

/-- The smoothed tests of one torus: full weight for the replacements above, and the certificate
of P2:L1686–1706 on the closed support. -/
def ReplacementWeights {N : ℕ} [NeZero N] (d : Tests) (U : Config (Site N N) 3 → ℝ)
    (Cw dstar : ℝ) (B : ℕ → ℝ) (kf D Dsw : ℕ)
    (w : Bool → Site N N → ℕ → Config (Site N N ⊕ Site N N) 3 → ℝ) : Prop :=
  ∀ high y r, r ≤ kf → SquareWeight (w high y r) y r D B ∧
    (∀ q q' : Config (Site N N) 3, ReplacementAccepted d U Cw dstar Dsw high y r q q' →
      w high y r (joinState (q, q')) = 1) ∧
    ∀ q q' : Config (Site N N) 3, joinState (q, q') ∈ closure {z | 0 < w high y r z} →
      (∀ z ∉ ball y r, q z = q' z) →
      (∀ e : Bond N, e.1 ∈ ball y r ∨ e.tip ∈ ball y r →
        chord q e ≤ 3 * d.τ / 32 ∧ chord q' e ≤ 3 * d.τ / 32) ∧
      (q ∈ chart d.τ → SpinCertificate d U kf Dsw (d.δ ^ 20 / 4) y q q')

/-- Equal weights on matches of one torus with another. P2:L1769. -/
def ReplacementWeightsAgree {N N' : ℕ} [NeZero N] [NeZero N'] (kf D : ℕ) (same : Bool)
    (w : Bool → Site N N → ℕ → Config (Site N N ⊕ Site N N) 3 → ℝ)
    (w' : Bool → Site N' N' → ℕ → Config (Site N' N' ⊕ Site N' N') 3 → ℝ) : Prop :=
  ∀ (A : Finset (Site N N)) (A' : Finset (Site N' N')) (S : ℕ) (m : Match A A' S),
    m.sameGrid = same → 2 * D ≤ S →
    ∀ (high : Bool) (r : ℕ), r ≤ kf → ∀ y : neighbourhood A S,
      y.val ∈ neighbourhood A (S - 2 * D) →
    ∀ z z', (∀ x : neighbourhood A S, z (.inl x.val) = z' (.inl (m.equiv x).val) ∧
        z (.inr x.val) = z' (.inr (m.equiv x).val)) →
      w high y.val r z = w' high (m.equiv y).val r z'

/-- The rule of one square with a given weight of the two fields. P2:L1708–1714, L1740–1753. -/
def MoveRule.SquareRule {N M : ℕ} [NeZero N] [NeZero M] {Y : Type*} [Fintype Y]
    {block : Site N N → Site M M} {obs : Y → Site M M}
    (j : MoveRule (Site N N) Y (Site M M) block obs 3)
    (w : Config (Site N N ⊕ Site N N) 3 → ℝ) (y : Site N N) (r : ℕ) (B : ℝ) (kf D : ℕ) : Prop :=
  j.IsCandidate B (block y) kf D ∧ (∀ mark, j.kind mark = .replacement) ∧
  (∀ s mark, ∀ z ∉ ball y r, (j.map mark s).1 z = s.1 z) ∧
  ∀ s mark, (s, mark) ∈ j.support → joinState (s.1, (j.map mark s).1) ∈ closure {z | 0 < w z}

end
end SigmaModel.Compact
