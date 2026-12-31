module

public import SigmaModel.Defs.Compact.Law
public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Defs.Euclid.Basic

/-!
# Conditional coordinates and potentials
p.cpt.inverse, P2:L2465–2497; p.grad.grids, P2:L2772–2796.
Frames are local isometries at the base field. No global gauge is chosen.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ContDiff

namespace SigmaModel.Stiff

open Compact

noncomputable section

abbrev Frame (d : ℕ) (X : Type) := X → Amb d → Amb (d + 1)

def IsFrame {d : ℕ} {X : Type} (T : X → Amb (d + 1)) (E : Frame d X) : Prop :=
  ∀ x, ‖T x‖ = 1 ∧ (∃ e : Amb d →ₗᵢ[ℝ] Amb (d+1), E x = e) ∧
    ∀ a, inner ℝ (T x) (E x a) = 0

/-- Local shortest rotation of a tangent vector; read only away from antipodes. -/
def transport {n : ℕ} (T T' v : Amb n) : Amb n :=
  v - (inner ℝ T' v / (1 + inner ℝ T T')) • (T + T')

def cutCoord {d : ℕ} (χ : PassProfile (1/32) (1/16)) (τ : ℝ) (z : Amb d) : Amb d :=
  χ.f (‖z‖ / τ) • z

def spinAt {d : ℕ} (T : Amb (d+1)) (E : Amb d → Amb (d+1)) (z : Amb d) : Amb (d+1) :=
  Real.sqrt (1 - ‖z‖ ^ 2) • T + E z

/-- The radial extension is specified by integrating its second derivative.
The cut profile is fixed before the strength and the wall index. -/
def radialG (χ : PassProfile (1/4) (1/2)) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, (r-t) *
    (χ.f t * (1 - t^2) ^ (-(3/2 : ℝ)) + (1-χ.f t))

def radialChord {d : ℕ} (χ : PassProfile (1/4) (1/2)) (z v : Amb d) : ℝ :=
  let a := Real.sqrt (1 - ‖v‖ ^ 2)
  1 - a + a * radialG χ ‖z‖ - inner ℝ v z

def penExtension (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (s : ℝ) : ℝ :=
  let f := fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))
  ∫ r in (0 : ℝ)..s, (s-r) * χ.f r * deriv (deriv f) r

def wallApprox (D : Tests) (ψ : PassProfile 1 2) (M : ℕ) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, (s-r) *
    (if r < 2*D.σ^2 then deriv (deriv D.wall) r * (1-ψ.f (M*(2*D.σ^2-r)))
     else 0)

/-- Only literal ingredients of the regular integral. Z is the history partition,
whose estimates are supplied by Hist. -/
structure ConditionalData (g : Grid) (d : ℕ) where
  φ : ℝ → ℝ
  tests : Tests
  b : ℝ
  incoming : Incoming g (d+1)
  centres : Config g.Y (d+1) → Config g.X (d+1)
  Z : Config g.X (d+1) × Config g.Y (d+1) → ℝ
  trunc : PassProfile (1/32) (1/16)
  radial : PassProfile (1/4) (1/2)
  penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)
  wallCut : PassProfile 1 2

variable {g : Grid} {d : ℕ}

def ConditionalData.pred (D : ConditionalData g d) (V : Config g.Y (d+1)) :=
  g.T D.φ D.incoming.K V

def ConditionalData.q (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (z : EuclidCoords g.X d) : g.X → Amb (d+1) :=
  fun x => spinAt (D.pred V x) (E x) (cutCoord D.trunc D.tests.τ (euclidSite z x))

def ConditionalData.quad (D : ConditionalData g d) (E : Frame d g.X)
    (z : g.X → Amb d) : ℝ :=
  (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (E x (z x)) (E y (z y))) / 2

def ConditionalData.W (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (z : EuclidCoords g.X d) : ℝ :=
  let u := fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)
  normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q V) (D.q V E z) +
    D.quad E (euclidSite z) - D.quad E u +
    (∑ x, Real.log (1 - ‖u x‖ ^ 2)) / (2 * D.b)

def ConditionalData.centreCoord (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (x : g.X) : Amb d :=
  WithLp.toLp 2 (fun k => inner ℝ (E x (WithLp.toLp 2 (Pi.single k 1)))
    (D.centres V x : Amb (d+1)))

def ConditionalData.J (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (M : ℕ) (z : EuclidCoords g.X d) : ℝ :=
  -Real.log (normalizedExtension (fun q => D.Z (q,V)) (D.q V E z)) / D.b +
    ∑ x, let s := radialChord D.radial (euclidSite z x) (D.centreCoord V E x)
         penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut M s / D.b

def ConditionalData.WM (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (M : ℕ) : EuclidCoords g.X d → ℝ :=
  D.W V E + D.J V E M

def ConditionalData.output (D : ConditionalData g d) (θ : ℝ) :=
  g.nextEnergy D.φ D.tests D.b (θ * D.b) D.incoming.U D.centres D.Z

def ConditionalData.H (_D : ConditionalData g d) (rate : ℝ)
    (w : g.Y → Amb (d+1)) (x : g.X) : ℝ :=
  ∑ Y, Real.exp (-rate * siteDist (g.index x) Y) * ‖w Y‖

/-- Local frame chart in the ambient coarse variables. It is used near V only,
where predictions stay nonzero and no denominator is zero. -/
def ConditionalData.localFrame (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (V' : Config g.Y (d+1)) (x : g.X) (u : Amb d) : Amb (d+1) :=
  transport (D.pred V x) (D.pred V' x) (E x u)

/-- The local potential family for differentiation. The coordinates are fixed;
only the external field and its local frame vary. -/
def ConditionalData.family (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (M : Option ℕ) (V' : Config g.Y (d+1)) :=
  match M with
  | none => D.W V' (D.localFrame V E V')
  | some m => D.WM V' (D.localFrame V E V') m

def ConditionalData.logIntegral (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (M : Option ℕ) (V' : Config g.Y (d+1)) : ℝ :=
  euclidFreeEnergy D.b (D.family V E M V')

/-- Interpolate v inside both penalty terms. Interpolating the entire modified
potential linearly instead need not have bounded local moments. -/
def ConditionalData.interpolate (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) (M : Option ℕ) (t : ℝ) (z : EuclidCoords g.X d) : ℝ :=
  let W := (1-t)*D.W V₀ E₀ z + t*D.W V₁ E₁ z
  match M with
  | none => W
  | some m =>
    W - ((1-t)*Real.log (normalizedExtension (fun q => D.Z (q,V₀)) (D.q V₀ E₀ z)) +
      t*Real.log (normalizedExtension (fun q => D.Z (q,V₁)) (D.q V₁ E₁ z))) / D.b +
    ∑ x, let v := (1-t) • D.centreCoord V₀ E₀ x + t • D.centreCoord V₁ E₁ x
         let s := radialChord D.radial (euclidSite z x) v
         penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b

end
end SigmaModel.Stiff
