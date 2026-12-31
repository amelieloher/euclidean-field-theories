module

public import SigmaModel.Defs.Mob.Geometry
public import SigmaModel.Defs.FormCalc.Basic
public import Mathlib.Analysis.Matrix.Normed

/-!
# Smooth directions and their derivatives

p.mob.direction/i–ii (L5270–L5277, L5282–L5348), e.mob.der (L5297–L5311).
The direction is one literal recursion on lifted cell offsets, common to all periods.
The differential uses the shared tangent frame. Its Euclidean Gram matrix has the
counting normalization in L5268.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

noncomputable section

/-- The error scale for a selected step at remaining stiffness `b`. -/
def mobEpsilon (b : ℝ) : ℝ := b ^ (-(1 / 3 : ℝ))

/-- The scaled mollification of `max(r,1-3cε)`, via the fixed unit-scale density. -/
def mobDenom (ρ : ℝ → ℝ) (c b r : ℝ) : ℝ :=
  ∫ u, max (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b) * ρ u

/-- Smoothed radial normalization on ambient spin space. -/
def mobNormalize {n : ℕ} (ρ : ℝ → ℝ) (c b : ℝ) (z : Amb n) : Amb n :=
  (mobDenom ρ c b ‖z‖)⁻¹ • z

/-- Smooth, even probability density on the unit interval used in L5297. -/
def IsMobMollifier (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ Function.Even ρ ∧ (∀ u, 0 ≤ ρ u) ∧
    (∀ u, 1 < |u| → ρ u = 0) ∧ Integrable ρ ∧ ∫ u, ρ u = 1

/-- A lifted child offset read in the parent. Legal inputs satisfy `s * d = sParent`. -/
def mobChild {s d sParent : ℕ} [NeZero sParent] (a : MobOffset d)
    (x : MobOffset s) : MobOffset sParent :=
  (Fin.ofNat sParent (s * a.1.val + x.1.val),
    Fin.ofNat sParent (s * a.2.val + x.2.val))

/-- The average of the same function on the child cells, at lifted offsets. -/
def mobChildAverage {n s d sParent : ℕ} [NeZero sParent]
    (y : (MobOffset s → Amb n) → Amb n) (q : MobOffset sParent → Amb n) : Amb n :=
  ((d : ℝ) ^ 2)⁻¹ • ∑ a : MobOffset d, y (fun x => q (mobChild a x))

/-- Period-independent ambient extension of the direction map of L5297–L5300. -/
def mobDirection {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (j : ℕ) (q : MobOffset (L ^ j) → Amb n) : Amb n :=
  if _hj : j = 0 then q (Fin.ofNat (L ^ j) 0, Fin.ofNat (L ^ j) 0)
  else
    let k := costNextLevel B j
    mobNormalize ρ c (B j) (mobChildAverage (s := L ^ k) (d := L ^ (j - k)) (sParent := L ^ j)
      (mobDirection (L := L) ρ c B k) q)
termination_by j
decreasing_by
  have hstep : 0 < max 1 ⌈B j ^ (2 / 3 : ℝ)⌉₊ :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact Nat.sub_lt (Nat.pos_of_ne_zero _hj) hstep

/-- The input `z_U` to the normalization at a nonzero level, in L5299. -/
def mobDirectionInput {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (j : ℕ) (q : MobOffset (L ^ j) → Amb n) : Amb n :=
  let k := costNextLevel B j
  mobChildAverage (s := L ^ k) (d := L ^ (j - k)) (sParent := L ^ j)
      (mobDirection (L := L) ρ c B k) q

/-- Tangential derivative in the fixed frame, with output as the row index. -/
def mobJacobian {n : ℕ} {ι : Type*} [Fintype ι]
    (y : (ι → Amb n) → Amb n) (q : Config ι n) : Matrix (Fin n) (ι × Fin n) ℝ :=
  Matrix.of fun i a => fderiv ℝ y (ambient q) (FormCalc.frame q a) i

/-- The matrix of `I_Q = √(t|Q|) (D_Q y_Q)*`, with the frame as the row index. -/
def mobDirectionAdjoint {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℝ) (y : (ι → Amb n) → Amb n) (q : Config ι n) : Matrix (ι × Fin n) (Fin n) ℝ :=
  Real.sqrt (t * Fintype.card ι) • (mobJacobian y q).transpose

/-- The Gram matrix `I_Q* I_Q`. -/
def mobGram {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℝ) (y : (ι → Amb n) → Amb n) (q : Config ι n) : Matrix (Fin n) (Fin n) ℝ :=
  let I := mobDirectionAdjoint t y q
  I.transpose * I

/-- Orthogonal projection onto the tangent hyperplane for a unit direction. -/
def mobProjection {n : ℕ} (e : Amb n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.vecMulVec e e

end

end SigmaModel
