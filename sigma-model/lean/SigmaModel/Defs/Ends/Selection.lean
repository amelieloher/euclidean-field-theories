module

public import SigmaModel.Defs.Moves.Selection
public import SigmaModel.Defs.Replace.Energy

/-!
# u.cpt.mass-fill, u.cpt.ordinary-replace (P2:L1651–1684, L1740)
Local tests on the same fine spins and square supports as the flow moves.
The two power tests use only bonds meeting the recorded support.
-/

@[expose] public section

namespace SigmaModel.Compact

noncomputable section

/-- Total chord power on bonds meeting the support, including its boundary. -/
def replacementPower {R : ℕ} [NeZero R] (q : Config (Site R R) 3)
    (P : Finset (Site R R)) : ℝ :=
  ∑ e ∈ Replace.touchingBonds P, chord q e ^ p

/-- P2:L1659. The radius is at most 3l−1 and rate times 6l is at most six.
The test has strict margin at the candidates of the filling proof. -/
def replacementBalance {R : ℕ} [NeZero R] (q q' : Config (Site R R) 3)
    (P : Finset (Site R R)) : ℝ :=
  Real.exp 6 * replacementPower q' P - Real.exp (-6) * replacementPower q P

/-- P2:L1673, L1683. The first test uses the shell bound Cw/rate² on the
sum of weights; the second uses absolute variation on all touched bonds. -/
def OrdinaryReplacementTest {R : ℕ} [NeZero R] (d : Tests) (Cw a : ℝ)
    (q q' : Config (Site R R) 3) (P : Finset (Site R R)) : Prop :=
  (∀ e ∈ Replace.touchingBonds P, Cw * d.rate⁻¹ ^ 2 * chord q' e ^ p ≤ a) ∨
  localPowerVariation q q' P ≤ a

/-- Full-acceptance margins before smoothing, P2:L1724, L1730, L1740–1746.
Only touched chords are tested, also when one endpoint is outside the chart. -/
def ReplacementCandidate {R : ℕ} [NeZero R] (d : Tests)
    (U : Config (Site R R) 3 → ℝ) (y : Site R R) (r : ℕ)
    (q q' : Config (Site R R) 3) : Prop :=
  (∀ z ∉ ball y r, q' z = q z) ∧
  (∀ e ∈ Replace.touchingBonds (ball y r),
    chord q e ≤ d.τ / 16 ∧ chord q' e ≤ d.τ / 16) ∧
  spinEnergy d U q' ≤ spinEnergy d U q - d.δ ^ 20

/-- Candidate availability for each failed spin selection and each active high-energy
switch. The centre and radius are chosen after the configuration, within distance and size `k`.
The full-acceptance margin holds before local retraction and smoothing. -/
def ReplacementChoices {R : ℕ} [NeZero R] (d : Tests)
    (U : Config (Site R R) 3 → ℝ) (Cw dstar : ℝ) (l k : ℕ) : Prop :=
  ∀ q : Config (Site R R) 3, Ecut d.rate q ≤ 6*d.T →
    (∀ x, 3*d.T < weightedEnergy d.rate q x →
      ∃ y ∈ ball x k, ∃ r ≤ k, ∃ q',
        ReplacementCandidate d U y r q q' ∧ r < 3*l ∧
        replacementBalance q q' (ball y r) ≤ -2*dstar) ∧
    (∀ (e : Bond R) (x : Site R R), e.1 = x ∨ e.tip = x → d.δ ≤ chord q e →
      ∃ y ∈ ball x k, ∃ r ≤ k, ∃ q',
        ReplacementCandidate d U y r q q' ∧
        ((r < 3*l ∧ replacementBalance q q' (ball y r) ≤ -2*dstar) ∨
          OrdinaryReplacementTest d Cw (d.T/8) q q' (ball y r)))

end
end SigmaModel.Compact
