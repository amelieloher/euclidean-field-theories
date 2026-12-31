module

public import SigmaModel.Defs.Loc.Chords
public import SigmaModel.Defs.Lift.Square
public import SigmaModel.Statements.Bg.Gauss.FlatCutoff

/-!
# Chord weights and local cutoff sets

x.s1011.chords, L3986 and L4382; p.lift.one/construct, L4018–L4020;
p.lift.one/error, L4058–L4063. Each distance from an input site is in fine units.
-/

@[expose] public section

open scoped Matrix
namespace SigmaModel

noncomputable section

namespace TorusChain

variable (X : TorusChain) {n : ℕ}

/-- Fine distance from the input anchor to an output site, measured to the block centre. -/
def liftParentDist (g : StepGrid) (i : ℕ) (x : X.Grp i) (Y : X.Grp (i + 1)) : ℝ :=
  ⨅ z : {z : Lattice // (X.per (i + 1)).proj z = Y}, g.centreDist ((X.per i).lift x) z

/-- The scale-weighted chords for an input/output pair. -/
def liftFineChord (b : ℝ) (i : ℕ) (q : Config (X.Grp i) n) (e : EdgeOf (X.Grp i)) : ℝ :=
  Real.sqrt b * ‖(X.per i).diff q e‖

/-- Chord at the parent of an input site. -/
def liftParentChord (g : StepGrid) (b : ℝ) (i : ℕ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (x : X.Grp i) : ℝ :=
  Real.sqrt b * ‖(q x : Amb n) - V ((X.per i).blockOf g (X.per (i + 1)) x)‖

/-- The weight before clipping. The spatial output chord uses the output strength. -/
def liftChordWeight (g : StepGrid) (b b' c : ℝ) (i : ℕ) (x : X.Grp i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : ℝ :=
  1 + (∑ e : EdgeOf (X.Grp i),
    Real.exp (-c * (X.per i).dist x e.1) * X.liftFineChord b i q e) +
  (∑ e : EdgeOf (X.Grp (i + 1)),
    Real.exp (-c * X.liftParentDist g i x e.1) * X.liftFineChord b' (i + 1) V e) +
  (∑ y, Real.exp (-c * (X.per i).dist x y) * X.liftParentChord g b i q V y)

/-- For a local patch, include the full blocks of all sites which occur. -/
def liftBlocks (g : StepGrid) (i : ℕ) (x : X.Grp i) (r : ℝ) :
    Finset (X.Grp (i + 1)) :=
  open Classical in
  Finset.univ.filter fun Y => X.liftParentDist g i x Y ≤ r

/-- Sites of the selected full blocks, which can wrap on a torus. -/
def liftBlockSites (g : StepGrid) (i : ℕ) (S : Finset (X.Grp (i + 1))) :
    Finset (X.Grp i) :=
  open Classical in
  Finset.univ.filter fun y => (X.per i).blockOf g (X.per (i + 1)) y ∈ S

/-- The three families of scaled chords of a patch. Use edges with both endpoints in
the patch. A larger patch will then contain every edge needed at the smaller radius. -/
def liftPatchChords (g : StepGrid) (b b' : ℝ) (i : ℕ) (S : Finset (X.Grp (i + 1)))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    (EdgeOf (X.Grp i) ⊕ EdgeOf (X.Grp (i + 1)) ⊕ X.Grp i) → ℝ :=
  open Classical in
  let T := X.liftBlockSites g i S
  fun
  | .inl e => if e.1 ∈ T ∧ (X.per i).tip e ∈ T then X.liftFineChord b i q e else 0
  | .inr (.inl e) =>
    if e.1 ∈ S ∧ (X.per (i + 1)).tip e ∈ S then X.liftFineChord b' (i + 1) V e else 0
  | .inr (.inr x) => if x ∈ T then X.liftParentChord g b i q V x else 0

/-- A good neighbourhood means every tested scaled chord is at most s. -/
def LiftGood (g : StepGrid) (b b' : ℝ) (i : ℕ) (S : Finset (X.Grp (i + 1)))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : Prop :=
  ∀ e, X.liftPatchChords g b b' i S q V e ≤ Real.log b

/-- The common squared-chord cutoff at an input site. -/
def liftCutoff (g : StepGrid) (b b' : ℝ) (i : ℕ) (x : X.Grp i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : ℝ :=
  let s := Real.log b
  let d := X.liftPatchChords g b b' i (X.liftBlocks g i x (s ^ 14)) q V
  ∏ e, Bg.descendingCutoff (s ^ 2) ((2 * s) ^ 2) (d e ^ 2)

end TorusChain
end
end SigmaModel
