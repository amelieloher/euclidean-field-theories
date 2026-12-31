module

public import SigmaModel.Defs.Del.Costs
public import SigmaModel.Defs.Geom.Profile
public import SigmaModel.Statements.Bg.Sphere.ShortestRotation
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# x.del.insertion, x.del.insertionCost (P2:L3898–3912)
Half-integer sites relative to a face, uniform tangent-circle frame and fair
orientation. The measurable reference frame is a parameter until existence.
-/

@[expose] public section

namespace SigmaModel.Del

open Compact MeasureTheory
open scoped ENNReal

noncomputable section

variable {R : ℕ} [NeZero R]

def faceOffset (p x : Site R R) : E2 :=
  faceSite ((x.1-p.1).valMinAbs, (x.2-p.2).valMinAbs)

def testSquare (D s : ℝ) (p : Site R R) : Finset (Site R R) :=
  Finset.univ.filter fun x =>
    ∀ i : Fin 2, |faceOffset p x i| ≤ (Nat.ceil (20*D*s) : ℝ)

def insertionEvent (D s : ℝ) (p : Site R R) : Set (Spins R 3) :=
  {q | ∀ e : Bond R, e.1 ∈ testSquare D s p → e.tip ∈ testSquare D s p →
    chord q e < s^(-4 : ℝ)}

/-- The first tangent vector is measurable in the base; the second is its
oriented cross product with the base. Uniform circle coordinates remove
dependence on the particular reference direction. -/
def IsFrame (frame : Sph 3 → Sph 3) : Prop :=
  Measurable frame ∧ ∀ b, inner ℝ (frame b : Amb 3) (b : Amb 3) = 0

def frameVector (frame : Sph 3 → Sph 3) (b : Sph 3) (v : Sph 2) : Amb 3 :=
  (v.val 0) • (frame b : Amb 3) +
  (v.val 1) • WithLp.toLp 2 (crossProduct (WithLp.ofLp (b : Amb 3))
    (WithLp.ofLp (frame b : Amb 3)))

def profileAt (ψ : ℝ → ℝ) (radius t : ℝ) (frame : Sph 3 → Sph 3)
    (b : Sph 3) (v : Sph 2) (sign : Fin 2) (z : E2) : Amb 3 :=
  let a := frameVector frame b v
  let c := WithLp.toLp 2 (crossProduct (WithLp.ofLp (b : Amb 3)) (WithLp.ofLp a))
  let w := insertionProfile ψ radius t (ContinuousLinearEquiv.refl ℝ E2) z
  w 0 • a + ((if sign = 0 then 1 else -1) * w 1) • c + w 2 • (b : Amb 3)

/-- The base site is unchanged, lying in the exterior of the profile. -/
def insertionMap (ψ : ℝ → ℝ) (radius t : ℝ) (frame : Sph 3 → Sph 3)
    (p base : Site R R) (v : Sph 2) (sign : Fin 2) (q : Spins R 3) : Spins R 3 :=
  fun x =>
    let w := profileAt ψ radius t frame (q base) v sign (faceOffset p x)
    let a := Bg.shortestRotation (q base : Amb 3) w (q x : Amb 3)
    if h : a ≠ 0 then unitSpin a h else q x

/-- Base sites at a fixed positive horizontal displacement from each face. -/
def baseSite {R : ℕ} [NeZero R] (D s : ℝ) (p : Site R R) : Site R R :=
  p + ((Nat.ceil (7*D*s/2) : ZMod R), 0)

def BaseSites (D s : ℝ) (base : Site R R → Site R R) : Prop :=
  ∀ p, 3*D*s ≤ ‖faceOffset p (base p)‖ ∧ ‖faceOffset p (base p)‖ ≤ 4*D*s

/-- Literal profile replacement on a flat disk, with an arbitrary centre
offset from the reference face. This also permits a site at its centre. -/
def exactInsert (ψ : ℝ → ℝ) (radius t : ℝ) (frame : Sph 3 → Sph 3)
    (p : Site R R) (offset : E2) (b : Sph 3) (phase : Sph 2)
    (sign : Fin 2) (q : Spins R 3) : Spins R 3 :=
  fun x => if ‖faceOffset p x - offset‖ < 2*radius then
    let w := profileAt ψ radius t frame b phase sign (faceOffset p x - offset)
    if h : w ≠ 0 then unitSpin w h else q x
  else q x

def insertionCostOn (ψ : ℝ → ℝ) (D s : ℝ) (frame : Sph 3 → Sph 3)
    (base : Site R R → Site R R) (μ : Measure (Spins R 3))
    (f : Spins R 3 → ℂ) (faces : Finset (Site R R)) : ℝ≥0∞ :=
  ∑ p ∈ faces, ∫⁻ q in insertionEvent D s p,
    (∑ sign : Fin 2, ∫⁻ v, ENNReal.ofReal
      (‖f (insertionMap ψ (D*s) s frame p (base p) v sign q) - f q‖^2)
      ∂sphUnif 2) / 2 ∂μ

end
end SigmaModel.Del

