module

public import SigmaModel.Defs.Gap.Vertex

/-! # x.gap.rectangle (P2:L5843–5852, L6059, L6155–6159). -/

@[expose] public section

namespace SigmaModel.Gap

noncomputable section

/-- Take a subinterval along the chosen coordinate, leaving the other side intact.
The coordinate true means the first axis. -/
def Rectangle.slice {w : ℕ} (D : Rectangle w) (axis : Bool) (k len : ℕ) : Rectangle w :=
  if axis then ⟨D.origin + ((k : ZMod w),0), len,D.height⟩
  else ⟨D.origin + (0,(k : ZMod w)), D.width,len⟩

def Rectangle.axisLength {w : ℕ} (D : Rectangle w) (axis : Bool) : ℕ :=
  if axis then D.width else D.height

/-- Four candidate cuts, of width g and b consecutive rows, at common depth k.
The axis is the normal coordinate. -/
def cutSet {w : ℕ} (D : Fin 4 → Rectangle w) (axis : Fin 4 → Bool)
    (k b : ℕ) : Finset (Site w w) :=
  Finset.univ.biUnion fun i => ((D i).slice (axis i) k b).sites

def cutGeometry {w : ℕ} (D : Fin 4 → Rectangle w) (axis : Fin 4 → Bool)
    (g : ℕ) : Prop :=
  (∀ i, (D i).valid ∧ (D i).axisLength (axis i) = 3*g ∧
    (D i).axisLength (!(axis i)) = g) ∧
  ∀ i j, i ≠ j → Disjoint (D i).sites (D j).sites

/-- The two prescribed ends of an overlap split. For a full circle there are
two overlaps, with starts k and k+floor(N/2). -/
def Rectangle.ends {w : ℕ} (D : Rectangle w) (axis : Bool) (k b : ℕ) :
    Finset (Site w w) × Finset (Site w w) :=
  let N := D.axisLength axis
  if N = w then
    (((D.slice axis (k+b) (N/2-b)).sites),
      ((D.slice axis (k+N/2+b) (N-N/2-b)).sites))
  else ((D.slice axis 0 k).sites, (D.slice axis (k+b) (N-k-b)).sites)

def Rectangle.legalSplit {w : ℕ} (D : Rectangle w) (axis : Bool) (k b : ℕ) : Prop :=
  let N := D.axisLength axis
  D.allowed ∧ N = D.longest ∧ 1 ≤ b ∧ b < N/2 ∧
    (if N = w then k < N else N/3 ≤ k ∧ k+b ≤ 2*N/3)

/-- Shift a rectangle by k signed steps along its normal coordinate. -/
def Rectangle.shiftNormal {w : ℕ} (D : Rectangle w) (axis : Bool) (k : ℤ) :
    Rectangle w :=
  ⟨D.origin + (if axis then ((k : ZMod w),0) else (0,(k : ZMod w))),
    D.width,D.height⟩

def Rectangle.normalBox {w : ℕ} (D : Rectangle w) (axis : Bool) (k : ℕ) :
    Rectangle w :=
  (D.shiftNormal axis (-(k : ℤ))).slice axis 0 (D.axisLength axis+2*k)

def Rectangle.outerStrips {w : ℕ} (D : Rectangle w) (axis : Bool) (k : ℕ) :
    Finset (Site w w) :=
  ((D.shiftNormal axis (-(2*k : ℤ))).slice axis 0 k).sites ∪
    ((D.slice axis (D.axisLength axis+k) k).sites)

/-- Trial collars can advance in opposite directions on a circle. The second
start k' is a lifted coordinate, between k and k+N. -/
def Rectangle.trialEnds {w : ℕ} (D : Rectangle w) (axis : Bool) (k k' b : ℕ) :
    Finset (Site w w) × Finset (Site w w) :=
  let N := D.axisLength axis
  if N = w then
    ((D.slice axis (k+b) (k'-k-b)).sites,
      (D.slice axis (k'+b) (k+N-k'-b)).sites)
  else D.ends axis k b

def Rectangle.trialLegal {w : ℕ} (D : Rectangle w) (axis : Bool) (k k' b : ℕ) : Prop :=
  let N := D.axisLength axis
  D.allowed ∧ N = D.longest ∧ 1 ≤ b ∧
    if N = w then k < N ∧ k+b+N/4 ≤ k' ∧ k'+b+N/4 ≤ k+N
    else N/3 ≤ k ∧ k+b ≤ 2*N/3

/-- Central strip of half-width u(y) in the trial collars. -/
def Rectangle.tapered {w : ℕ} (D : Rectangle w) (axis : Bool)
    (k k' B : ℕ) (u : ℕ → ℕ) : Finset (Site w w) :=
  let h := D.axisLength (!axis)
  let strip := fun o => (Finset.range h).biUnion fun y =>
    (Finset.range (2*u y+1)).image fun x =>
      let z := o+B-u y+x
      D.origin + (if axis then ((z : ZMod w),(y : ZMod w))
        else ((y : ZMod w),(z : ZMod w)))
  if D.axisLength axis = w then strip k ∪ strip k' else strip k

end
end SigmaModel.Gap
