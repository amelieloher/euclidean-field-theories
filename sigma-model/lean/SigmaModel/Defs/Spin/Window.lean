module

public import SigmaModel.Defs.Obs.Torus
public import SigmaModel.Statements.Bg.Sphere.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Windows and centred tests

x.s89.conditional, e.spin.value and u.s89.cutoff (L3291–L3295, L3395–L3416).
The lifted square and its internal bonds precede projection to a period.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- The chord scale g_i of L2725. -/
def spinNoise (b : ℝ) : ℝ := (Real.sqrt b)⁻¹

/-- Radius of an input or output window, allowing the multiplier of L5194–L5210. -/
def spinRadius (a b : ℝ) : ℕ := ⌈a * (⌈Real.log b ^ 10⌉₊ : ℝ)⌉₊

/-- The output radius of the enlarged prediction (L5196), before merging any tests. -/
def spinOutputRadius (a b : ℝ) : ℕ := ⌈a / 2⌉₊ * spinRadius 1 b

/-- Lifted maximum-norm square, including its boundary. -/
def spinWindow (o : Lattice) (r : ℕ) : Finset Lattice :=
  Fintype.piFinset fun μ => Finset.Icc (o μ - (r : ℤ)) (o μ + r)

/-- The centre belongs to the square, also at radius zero. -/
theorem spinWindow_centre (o : Lattice) (r : ℕ) : o ∈ spinWindow o r := by
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
  intro μ
  omega

/-- Restrict a configuration on a period to a lifted window. -/
def spinRestrict {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G) (S : Finset Lattice)
    (q : Config G n) : Config S n :=
  fun x => q (T.proj x.1)

/-- The positive directions of internal nearest-neighbour bonds. -/
def spinBonds (S : Finset Lattice) : Finset (S × S) :=
  Finset.univ.filter fun e => ∃ μ : Fin 2, e.2.1 = e.1.1 + unitStep μ

/-- D_i(a); the multiplier here is for the chord threshold, not the window radius. -/
def spinGood {n : ℕ} {S : Finset Lattice} (b a : ℝ) (q : Config S n) : Prop :=
  ∀ e ∈ spinBonds S, ‖(q e.2 : Amb n) - q e.1‖ ≤ a * spinNoise b * Real.log b ^ 2

/-- Chord product used as an extension by zero, L3406–L3411. -/
def spinChordCutoff {n : ℕ} {S : Finset Lattice} (χ : ℝ → ℝ) (b : ℝ)
    (q : S → Amb n) : ℝ :=
  ∏ e ∈ spinBonds S, χ (‖q e.2 - q e.1‖ / (spinNoise b * Real.log b ^ 2))

/-- The size of a configuration in the seminorm, L3397. The empty supremum is zero. -/
def spinSize {n : ℕ} {S : Finset Lattice} (o : S) (b J : ℝ) (q : Config S n) : ℝ≥0∞ :=
  1 + ⨆ y : {y : S // y ≠ o},
    ENNReal.ofReal (‖(q y.1 : Amb n) - q o‖ /
      (J * spinNoise b * euclNorm (y.1.1 - o.1) ^ 2))

/-- These tangent variations fix the centre, since the radius there is zero. -/
def SpinVelocity {n : ℕ} {S : Finset Lattice} (o : S) (b : ℝ)
    (q : Config S n) (u : S → Amb n) : Prop :=
  ∀ y, inner ℝ (q y : Amb n) (u y) = 0 ∧
    ‖u y‖ ≤ spinNoise b * euclNorm (y.1 - o.1) ^ 2

/-- The extended seminorm in L3398. Finiteness is part of any real-valued bound. -/
def spinSemi {n : ℕ} {S : Finset Lattice} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (o : S) (b J : ℝ) (m : ℕ) (F : (S → Amb n) → E) : ℝ≥0∞ :=
  ⨆ (q : Config S n) (_ : spinGood b 3 q) (u : S → Amb n) (_ : SpinVelocity o b q u),
    ENNReal.ofReal (‖fderiv ℝ F (Bg.ambientConfig q) u‖) / spinSize o b J q ^ m

/-- The profile k of L3302. -/
def spinDecay (d : ℝ) : ℝ := ((1 + d) ^ 10)⁻¹

end

end SigmaModel
