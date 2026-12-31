module

public import SigmaModel.Defs.Compact.Law
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# d.tilt.sampling, P2:L4556–4582
Literal piece densities, the vertex product law and the terminal energy.
The maps are supplied by the sampling existence theorem, with shared maps
for all ordered shapes. Shape parameters are lengths in spin-grid units.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Cal

open Compact

noncomputable section

abbrev Vertex (n : ℕ) := Sph n × (Fin 3 → unitInterval)

abbrev Vertices (R K n : ℕ) := Site (R / K) (R / K) → Vertex n

def vertexProduct (R K n : ℕ) [NeZero (R / K)] : Measure (Vertices R K n) :=
  Measure.pi fun _ => (sphUnif n).prod (Measure.pi fun _ => (volume : Measure unitInterval))

abbrev Box (a b : ℕ) := Fin (a+1) × Fin (b+1)

def boundary (a b : ℕ) : Finset (Box a b) :=
  Finset.univ.filter fun x =>
    x.1.val = 0 ∨ x.1.val = a ∨ (0 < b ∧ (x.2.val = 0 ∨ x.2.val = b))

def pieceBonds (a b : ℕ) : Finset (Box a b × Box a b) :=
  Finset.univ.filter fun xy =>
    ((xy.1.1.val + 1 = xy.2.1.val ∧ xy.1.2 = xy.2.2) ∨
      (xy.1.1 = xy.2.1 ∧ xy.1.2.val + 1 = xy.2.2.val)) ∧
    (b = 0 ∨ xy.1 ∉ boundary a b ∨ xy.2 ∉ boundary a b)

def fill {a b n : ℕ} (v : Config (boundary a b) n) (u : Config (Box a b) n) :
    Config (Box a b) n :=
  fun x => if h : x ∈ boundary a b then v ⟨x,h⟩ else u x

def pieceWeight {a b n : ℕ} (K : ℕ) (a₂ : ℝ) (cut : PassProfile 1 2)
    (q : Config (Box a b) n) : ℝ :=
  ∏ e ∈ pieceBonds a b, cut.f
    (K * ‖(q e.1 : Amb n) - (q e.2 : Amb n)‖ / if b = 0 then 8 else a₂)

def pieceZ {a b n : ℕ} (K : ℕ) (a₂ : ℝ) (cut : PassProfile 1 2)
    (v : Config (boundary a b) n) : ℝ :=
  ∫ u, pieceWeight K a₂ cut (fill v u) ∂productUnif (Box a b) n

def pieceLaw {a b n : ℕ} (K : ℕ) (a₂ : ℝ) (cut : PassProfile 1 2)
    (v : Config (boundary a b) n) : Measure (Config (Box a b) n) :=
  ((productUnif (Box a b) n).withDensity fun u =>
    ENNReal.ofReal (pieceWeight K a₂ cut (fill v u) / pieceZ K a₂ cut v)).map (fill v)

/-- The sides and faces use the very same map for equal ordered lengths. -/
structure Samplers (n : ℕ) where
  sample : ∀ a b : ℕ, Config (boundary a b) n × unitInterval → Config (Box a b) n

def axisWidth (K R y : ℕ) : ℕ := K + if y = 0 then R % K else 0

def axisCell (K R x : ℕ) : ℕ := if x < K + R % K then 0 else (x-R%K)/K

def corner {R K n : ℕ} (ω : Vertices R K n) (y : Site (R/K) (R/K)) : Sph n :=
  (ω y).1

def sideLen {R K : ℕ} (y : Site (R/K) (R/K)) (i : Fin 2) : ℕ :=
  axisWidth K R (if i = 0 then y.1.val else y.2.val)

def sideBoundary {R K n : ℕ} (ω : Vertices R K n) (y : Site (R/K) (R/K))
    (i : Fin 2) : Config (boundary (sideLen y i) 0) n :=
  fun z => if z.val.1.val = 0 then corner ω y
    else corner ω (y + step (R/K) (R/K) i)

def sideOutput {R K n : ℕ} (S : Samplers n) (ω : Vertices R K n)
    (y : Site (R/K) (R/K)) (i : Fin 2) : Config (Box (sideLen y i) 0) n :=
  S.sample _ _ (sideBoundary ω y i, (ω y).2 ⟨i.val, by omega⟩)

def boxRead {a b n : ℕ} (q : Config (Box a b) n) (x y : ℕ) (fallback : Sph n) :
    Sph n :=
  if hx : x < a+1 then if hy : y < b+1 then q (⟨x,hx⟩,⟨y,hy⟩) else fallback
  else fallback

def sideRead {R K n : ℕ} (S : Samplers n) (ω : Vertices R K n)
    (y : Site (R/K) (R/K)) (i : Fin 2) (x : ℕ) : Sph n :=
  boxRead (sideOutput S ω y i) x 0 (corner ω y)

def faceBoundary {R K n : ℕ} (S : Samplers n) (ω : Vertices R K n)
    (y : Site (R/K) (R/K)) :
    Config (boundary (sideLen y 0) (sideLen y 1)) n :=
  fun z =>
    if z.val.2.val = 0 then sideRead S ω y 0 z.val.1.val
    else if z.val.2.val = sideLen y 1 then
      sideRead S ω (y + step (R/K) (R/K) 1) 0 z.val.1.val
    else if z.val.1.val = 0 then sideRead S ω y 1 z.val.2.val
    else sideRead S ω (y + step (R/K) (R/K) 0) 1 z.val.2.val

def faceOutput {R K n : ℕ} (S : Samplers n) (ω : Vertices R K n)
    (y : Site (R/K) (R/K)) : Config (Box (sideLen y 0) (sideLen y 1)) n :=
  S.sample _ _ (faceBoundary S ω y, (ω y).2 2)

def owner (R K : ℕ) (x : Site R R) : Site (R/K) (R/K) :=
  ((axisCell K R x.1.val : ZMod (R/K)), (axisCell K R x.2.val : ZMod (R/K)))

def output {R K n : ℕ} (S : Samplers n) (ω : Vertices R K n) : Config (Site R R) n :=
  fun x =>
    let y := owner R K x
    boxRead (faceOutput S ω y) (x.1.val - terminalStart K R y.1.val)
      (x.2.val - terminalStart K R y.2.val) (corner ω y)

def spinSite (R K : ℕ) (y : Site (R/K) (R/K)) : Site R R :=
  ((terminalStart K R y.1.val : ZMod R), (terminalStart K R y.2.val : ZMod R))

def faceSites {R K : ℕ} (y : Site (R/K) (R/K)) : Finset (Site R R) :=
  Finset.univ.image fun z : Box (sideLen y 0) (sideLen y 1) =>
    spinSite R K y + ((z.1.val : ZMod R), (z.2.val : ZMod R))

def incident {R K : ℕ} (y : Site (R/K) (R/K)) : Finset (Site R R) :=
  faceSites y ∪ faceSites (y - step (R/K) (R/K) 0) ∪
    faceSites (y - step (R/K) (R/K) 1) ∪
    faceSites (y - step (R/K) (R/K) 0 - step (R/K) (R/K) 1)

def incidentSet {R K : ℕ} (D : Finset (Site (R/K) (R/K))) : Finset (Site R R) :=
  D.biUnion incident

def energy {R K n : ℕ} [NeZero (R/K)] (S : Samplers n)
    (W : Config (Site R R) n → ℝ) (a₂ : ℝ) (cut : PassProfile 1 2)
    (ω : Vertices R K n) : ℝ :=
  W (output S ω) -
    (∑ y : Site (R/K) (R/K), ∑ i : Fin 2,
      Real.log (pieceZ K a₂ cut (sideBoundary ω y i))) -
    ∑ y : Site (R/K) (R/K), Real.log (pieceZ K a₂ cut (faceBoundary S ω y))

def vertexLaw {R K n : ℕ} [NeZero (R/K)] (S : Samplers n)
    (W : Config (Site R R) n → ℝ) (a₂ : ℝ) (cut : PassProfile 1 2) :
    Measure (Vertices R K n) :=
  normalize ((vertexProduct R K n).withDensity fun ω =>
    ENNReal.ofReal (Real.exp (-energy S W a₂ cut ω)))

def terminalEnergy {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U Z : Config (Site R R) n → ℝ) (q : Config (Site R R) n) : ℝ :=
  b * (U q + t.V q) - Real.log (Z q)

end
end SigmaModel.Cal
