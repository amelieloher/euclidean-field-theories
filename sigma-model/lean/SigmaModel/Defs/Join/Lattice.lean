module

public import SigmaModel.Defs.Compact.Grid
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# l.del.join/lattice, (a), L2–L4 (P2:L4070–4089, L4370–4372, L4530)

The closed coordinate boxes are `Compact.ball` (also on `Site 0 0`).
The excess uses `energyOn 1`; multiplying by β gives the microscopic energy
increment by P2:L4074. No global energy or infinite sum is used.
-/

@[expose] public section

namespace SigmaModel

open Compact

/-- A box with its neighbouring layer embedded; period zero is the plane. -/
def JoinFits (p r : ℕ) : Prop :=
  p = 0 ∨ 2 * r + 3 ≤ p

/-- Strict annulus a < radius < b, in the embedded coordinate square. -/
def joinAnnulus {p : ℕ} (o : Site p p) (a b : ℕ) : Finset (Site p p) :=
  ball o (b - 1) \ ball o a

/-- The square ring of radius r (r positive in the statements). -/
def joinRing {p : ℕ} (o : Site p p) (r : ℕ) : Finset (Site p p) :=
  ball o r \ ball o (r - 1)

/-- A unit-speed-bound path on [0, length], changing only P and with energy
on Q bounded by height. On this finite support, the angle inequality bounds the
length in maximum sitewise geodesic distance and implies continuity there.
The statements use Q containing P. The absolute local height makes reversal
and concatenation possible without choosing a representative of an infinite energy. -/
def JoinPath {p : ℕ} (Q P : Finset (Site p p)) (q q' : Config (Site p p) 3)
    (length height : ℝ) : Prop :=
  0 ≤ length ∧ ∃ v : ℝ → Config (Site p p) 3, v 0 = q ∧ v length = q' ∧
    (∀ t ∈ Set.Icc 0 length, ∀ x ∉ P, v t x = q x) ∧
    (∀ s ∈ Set.Icc 0 length, ∀ t ∈ Set.Icc 0 length, ∀ x,
      InnerProductGeometry.angle (v s x : Amb 3) (v t x : Amb 3) ≤ |s - t|) ∧
    ∀ t ∈ Set.Icc 0 length, energyOn 1 Q (v t) ≤ height

/-- P2:L4074: β multiplies every normalized local energy increment. -/
theorem joinEnergy_scale {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (q : Config (Site t w) n) : energyOn β Q q = β * energyOn 1 Q q := by
  unfold energyOn
  simp only [Finset.mul_sum, bondEnergy]
  congr 1
  funext i
  congr 1
  funext x
  ring

end SigmaModel
