module

public import SigmaModel.Defs.Moves.Rules
public import SigmaModel.Defs.Cluster.Grid

/-!
# u.cpt.trace, u.cpt.mass-flow, u.cpt.running (P2:L1541–1706)

The projected flow and local tests used prior to normalizing the failure density.
The certificates use only changed bonds and the truncated weighted sum.
-/

@[expose] public section

open scoped BigOperators
namespace SigmaModel.Compact

noncomputable section

def IsProjectedPath {X : Type*} {n : ℕ} (η : X → ℝ) (z : Sph n)
    (q : Config X n) (F : ℝ → Config X n) : Prop :=
  ∀ t x, (F t x : Amb n) = projectedFlow (η x) t z (q x)

/-- Second derivative at time zero of an energy along the projected flow in one direction `z`,
including the acceleration of the spins. P2:L1592. -/
def flowSecond {X : Type*} [Fintype X] {n : ℕ} (η : X → ℝ)
    (B : Config X n → ℝ) (q : Config X n) (z : Sph n) : ℝ :=
  deriv (deriv (fun t =>
    normalizedExtension B (fun x => projectedFlow (η x) t z (q x)))) 0

def flowFirst {X : Type*} [Fintype X] {n : ℕ} (η : X → ℝ)
    (B : Config X n → ℝ) (q : Config X n) (z : Sph n) : ℝ :=
  deriv (fun t => normalizedExtension B (fun x => projectedFlow (η x) t z (q x))) 0

/-- Trace of the second derivative along the projected flows: the sum of `flowSecond` over the
standard Euclidean basis. P2:L1541–1547. -/
def flowTrace {X : Type*} [Fintype X] {n : ℕ} (η : X → ℝ)
    (B : Config X n → ℝ) (q : Config X n) : ℝ :=
  ∑ i : Fin n, deriv (deriv (fun t =>
    normalizedExtension B (fun x =>
      let z : Sph n := ⟨EuclideanSpace.single i 1, by simp⟩
      projectedFlow (η x) t z (q x)))) 0

/-- The fixed log cutoff used for ordinary moves, P2:L1586–1588.
The radius is at least two whenever the formula is used. -/
def logMoveCutoff {R : ℕ} (y : Site R R) (r : ℕ) (x : Site R R) : ℝ :=
  max 0 (min 1 (1 - Real.log (max 1 (siteMaxDist x y) : ℕ) / Real.log r))

/-- One through radius l, zero from 2l. P2:L1618. -/
def massMoveCutoff {R : ℕ} (y : Site R R) (l : ℕ) (x : Site R R) : ℝ :=
  max 0 (min 1 (2 - (siteMaxDist x y : ℝ) / l))

def cutoffPower {R n : ℕ} [NeZero R] (η : Site R R → ℝ)
    (q : Config (Site R R) n) : ℝ :=
  ∑ e : Bond R, η e.1 * η e.tip * chord q e ^ 2

def squarePower {R n : ℕ} [NeZero R] (q : Config (Site R R) n)
    (x : Site R R) (l : ℕ) : ℝ :=
  ∑ e : Bond R, if e.1 ∈ ball x l ∧ e.tip ∈ ball x l then chord q e ^ p else 0

def localPowerChange {R n : ℕ} [NeZero R] (q q' : Config (Site R R) n)
    (P : Finset (Site R R)) : ℝ :=
  ∑ e : Bond R, if e.1 ∈ P ∨ e.tip ∈ P then chord q' e ^ p - chord q e ^ p else 0

def localPowerVariation {R n : ℕ} [NeZero R] (q q' : Config (Site R R) n)
    (P : Finset (Site R R)) : ℝ :=
  ∑ e : Bond R, if e.1 ∈ P ∨ e.tip ∈ P then |chord q' e ^ p - chord q e ^ p| else 0

/-- Local sufficient test for decrease of every full weighted energy, P2:L1647.
All the affected bonds have distance at most k from the centre. -/
def decreasesCertificate {R n : ℕ} [NeZero R] (rate : ℝ) (k : ℕ)
    (P : Finset (Site R R)) (q q' : Config (Site R R) n) : Prop :=
  localPowerChange q q' P +
    (Real.exp (rate * k) - 1) * localPowerVariation q q' P ≤ 0

/-- One spin move, with the two options of P2:L1686–1706. The first option bounds the rise of
every weighted sum. At n=3 the ordinary replacement (P2:L1267–1273, L1671–1675)
changes a square of radius 4u^{-5/4}, with the weighted rise bounded by T/8. The second option is the decrease itself: at n=3 the filling (P2:L1656–1662) has weights
between e^{-6} and e^6 on the changed bonds.
The strict margin below τ/8 is used for CompactEnergyMoveCount. -/
def SpinCertificate {R n : ℕ} [NeZero R] (d : Tests) (U : Config (Site R R) n → ℝ)
    (k D : ℕ) (c₀ : ℝ) (y : Site R R) (q q' : Config (Site R R) n) : Prop :=
  ∃ r ≤ k,
    (∀ z ∉ ball y r, q z = q' z) ∧
    (∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r →
      chord q e ≤ 3 * d.τ / 32 ∧ chord q' e ≤ 3 * d.τ / 32) ∧
    spinEnergy d U q' - spinEnergy d U q ≤ -c₀ ∧
    (((∀ x, siteDist x y ≤ D → d.Ezero q x ≤ (3.8 : ℝ) * d.T) ∧
      ∀ x, weightedEnergy d.rate q' x ≤ weightedEnergy d.rate q x + d.T / 4) ∨
      ∀ x, weightedEnergy d.rate q' x ≤ weightedEnergy d.rate q x)

/-- The running-domain proof uses a bound on the temporary rise along a path,
in addition to the endpoint switch. P2:L1594, L1640, L1702–1706. -/
def PathRise {R n : ℕ} [NeZero R] (d : Tests) (q : Config (Site R R) n)
    (Q : ℝ → Config (Site R R) n) : Prop :=
  ∀ t, 0 ≤ t → t ≤ 1 → ∀ x, weightedEnergy d.rate (Q t) x ≤
    weightedEnergy d.rate q x + d.T / 4

end
end SigmaModel.Compact

