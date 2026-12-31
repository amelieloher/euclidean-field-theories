module

public import SigmaModel.Defs.Cost.Path
public import SigmaModel.Defs.Spin.Amplitude
public import SigmaModel.Defs.Loc.Geometry

/-!
# Microscopic directions and cell averages

x.s1213.mean and the observation window (L5149–L5156). The nesting identity is at L5261.
Use `meanDir` for the direction, including the zero-mean convention.
The corners are reduced modulo the periods after the lifted offsets are assigned.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

/-- Geometric window for an ordinary rectangular period (L5149–5150).
The two horizontal cells are disjoint even across the coordinate seam.
The density data live in `RegularSetup` and the longer history comes from `LocPrefixExtension`. -/
def MobRectWindow (L N j t w : ℕ) (B Pper : ℝ) : Prop :=
  j ≤ N ∧ 3 ≤ t ∧ 3 ≤ w ∧ 2 * L ^ j ≤ t ∧ L ^ j ≤ w ∧ LocMargin L N j t w B Pper

/-- Lifted offsets in a square of side `s`. -/
abbrev MobOffset (s : ℕ) := Fin s × Fin s

/-- A lifted offset read relative to the corner, with the torus wrapping afterwards. -/
def mobSite {t w s : ℕ} (a : Site t w) (x : MobOffset s) : Site t w :=
  a + ((x.1.val : ZMod t), (x.2.val : ZMod w))

/-- Microscopic spins on the literal offsets of a cell. This can also read a finite plane cell. -/
def mobCellSpins {t w n s : ℕ} (a : Site t w) (q : Config (Site t w) n) :
    Config (MobOffset s) n :=
  fun x => q (mobSite a x)

/-- The one-level normalization `s_i=(B_i/β)^ν`, using the common spin amplitude. -/
def mobAmplitude (n : ℕ) (β B : ℝ) : ℝ := spinAmplitude n 1 β B

/-- The normalized microscopic spin average `X_Q^i`. -/
def mobMean {ι : Type*} {n : ℕ} (s : ℝ) (Q : Finset ι) (q : Config ι n) : Amb n :=
  (s * Q.card)⁻¹ • ∑ x ∈ Q, (q x : Amb n)

/-- `A_{i,k}` on an aligned square, with child side `s` and `d` children per axis.
Use when the side `s * d` embeds in each period, or on the plane. -/
def mobAverage {t w : ℕ} {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (a : Site t w) (s d : ℕ) (f : Site t w → E) : E :=
  ((d : ℝ) ^ 2)⁻¹ • ∑ x : MobOffset d,
    f (a + (((s * x.1.val : ℕ) : ZMod t), ((s * x.2.val : ℕ) : ZMod w)))

/-- The mean direction of the right-hand neighbour of an embedded cell. -/
def mobRightDir {t w n : ℕ} (a : Site t w) (s : ℕ) (q : Config (Site t w) n) : Amb n :=
  meanDir q (square (a + ((s : ZMod t), 0)) s)

end

end SigmaModel
