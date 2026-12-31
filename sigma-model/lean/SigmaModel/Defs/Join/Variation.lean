module

public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma A, B (P2:L4162–4171 replaced), auxiliary target variations
The ambient normalized curves admit differentiation without a chosen sphere frame.
Their nonzero denominators and fixed-point properties are stated in Lemma A.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

/-- Unit bond energy on the sphere, extended in ambient coordinates. -/
def joinBond (w z : Amb 3) : ℝ :=
  1 - inner ℝ w z

/-- Defect relative to the target direction. -/
def joinDefect (c : Sph 3) (w : Amb 3) : ℝ :=
  joinBond c w

/-- Identification with the microscopic energy. -/
theorem joinBond_eq_bondEnergy {p : ℕ} (q : Config (Site p p) 3)
    (x : Site p p) (i : Fin 2) :
    bondEnergy 1 q x i = joinBond (q x) (q (x + step p p i)) := by
  have hx : ‖(q x : Amb 3)‖ = 1 := by simp
  have hy : ‖(q (x + step p p i) : Amb 3)‖ = 1 := by simp
  rw [bondEnergy, norm_sub_sq_real, hx, hy, joinBond]
  ring

def joinVector (c w : Sph 3) (a : Fin 3) : Amb 3 :=
  joinDefect c w • EuclideanSpace.single a (1 : ℝ) -
    (w : Amb 3) a • ((w : Amb 3) - (c : Amb 3))

def joinDrift (c w : Sph 3) : Amb 3 :=
  ((1 + joinDefect c w) / 3) •
    ((c : Amb 3) - inner ℝ (c : Amb 3) (w : Amb 3) • (w : Amb 3))

def joinRaw (c w : Sph 3) (a : Fin 3) (χ τ : ℝ) : Amb 3 :=
  (w : Amb 3) + (τ * χ) • joinVector c w a +
    (τ ^ 2 * χ ^ 2 / 2) • joinDrift c w

def joinCurve (c w : Sph 3) (a : Fin 3) (χ τ : ℝ) : Amb 3 :=
  Compact.hat (joinRaw c w a χ τ)

/-- The six symmetric evaluations, for a function of the direction and time. -/
def joinMean (f : Fin 3 → ℝ → ℝ) (ε : ℝ) : ℝ :=
  (∑ a, (f a ε + f a (-ε))) / 6

/-- The generator appearing in the second order symmetric expansion. -/
def joinSecond (f : Fin 3 → ℝ → ℝ) : ℝ :=
  ∑ a, deriv (deriv (f a)) 0

end
end SigmaModel
