module

public import SigmaModel.Defs.FormCalc.Score
public import SigmaModel.Defs.FormCalc.Products

/-!
# Screening forms in a finite box
e.scr.fix, e.scr.ball, e.scr.slow, e.scr.small, l.scr.wave, x.s1415.commform,
L5793–L5848, L5972–L5988 and L6024–L6032. The form graphs, minimum and spin
rotations are those of FormCalc. A cutoff acts on site labels, including repeated labels.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

open FormCalc

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The weighted sum E_s, restricted to a set of observed labels. -/
def screenLabelEnergy {ν : Measure (Config ι n)} (β : ℝ) (s : ι → ℝ)
    (V : FormSp ℝ ν 1) (D : Finset ι) : ℝ :=
  ∑ x ∈ D, s x ^ 2 * labelCost (fun y => s y / √β) V x

/-- Squared inverse norm in positive degree, by the joint graph of divergence and derivative. -/
def screenInverseSq {ν : Measure (Config ι n)} {p : ℕ} (w : ι → ℝ)
    (V : FormSp ℂ ν (p + 1)) : ℝ :=
  ‖minPair (hodgeGraph ℂ ν w p) V‖ ^ 2

/-- Rotation at the speeds of L5735, restricted to labels in D. -/
def screenRotation [DecidableEq ι] (ν : Measure (Config ι n)) (β : ℝ) (s : ι → ℝ)
    (D : Finset ι) (A : Matrix (Fin n) (Fin n) ℝ) : FormSp ℝ ν 1 :=
  cls ν (rotArr (fun x => if x ∈ D then √β / s x else 0) fun _ => A)

/-- The wedge of two rotation fields at given sites, with coincident sites allowed. -/
def screenRotationWedge [DecidableEq ι] (x y : ι) (B B' : Matrix (Fin n) (Fin n) ℝ)
    (q : Config ι n) (I : Idx ι n 2) : ℝ :=
  let V := rotArr (𝕜 := ℝ) (fun z => if z = x then 1 else 0) (fun _ => B) q
  let W := rotArr (𝕜 := ℝ) (fun z => if z = y then 1 else 0) (fun _ => B') q
  wedgeArr (fun j => V (fun _ => j)) (fun j => W (fun _ => j)) I

/-- The matrix commutator in the coordinate representation of rotations. -/
def screenComm (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * B - B * A

/-- The commutator two-form in L6026, with the so(n) metric of L370. -/
def screenCommForm [DecidableEq ι] (f : ι → ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Config ι n) (I : Idx ι n 2) : ℝ :=
  (∑ x, ∑ y, ∑ b ∈ planes n, ∑ b' ∈ planes n,
    let B := planeGen b.1 b.2
    let B' := planeGen b'.1 b'.2
    ((A.transpose * screenComm B B').trace / 2) * f x y *
      screenRotationWedge x y B B' q I) / 2

/-- The score term W_A in L6031. Here f x y is the profile centered at y. -/
def screenCommScore (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (f : ι → ι → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : Config ι n) : ι → Amb n :=
  fun y => ∑ b ∈ planes n,
    let B := planeGen b.1 b.2
    rotScore (𝕜 := ℝ) β c g (fun x => f x y) B (ambient q) • rotField (screenComm A B) q y

end

end SigmaModel
