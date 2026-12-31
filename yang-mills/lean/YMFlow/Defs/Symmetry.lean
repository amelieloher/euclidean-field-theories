/-
A symmetry is a signed permutation of the coordinates, as OpenAI's `Signed` (Apache License 2.0),
together with a translation; no code is copied from there.
-/
module

public import YMFlow.Defs.Lattice
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Symmetries of a lattice and the pull-back of fields

sections/07-large.tex:8: "A *symmetry* of a torus is a composition of translations, reflections
$x_i\mapsto k-x_i$ with $k\in\Z$, and permutations of the coordinates. For a symmetry~$\Theta$ let
$U^\Theta$ be the field with $U^\Theta(x\to x')=U(\Theta x\to\Theta x')$."
sections/07-large.tex:6: "$U(x'\to x)=U(x\to x')^{-1}$".

A symmetry is `x ↦ σ x + a` with `σ` a signed permutation of the coordinates. Every composition of
translations, reflections and permutations has this form, and every map of this form is such a
composition.
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {R : Type} [CommRing R]

/-- A symmetry `x ↦ σ x + shift` of the lattice (sections/07-large.tex:8). -/
structure Sym (R : Type) where
  /-- The permutation of the coordinates: coordinate `i` of `x` becomes coordinate `perm i`. -/
  perm : Equiv.Perm Dir
  /-- `true` means that coordinate `k` of the image is reflected. -/
  flip : Dir → Bool
  /-- The translation. -/
  shift : Pt R

/-- The sign `±1` of the image coordinate `k` (sections/07-large.tex:8). -/
def Sym.sgn (Θ : Sym R) (k : Dir) : R := if Θ.flip k then -1 else 1

/-- The action on points: `(Θ x)_k = ± x_{perm⁻¹ k} + shift_k` (sections/07-large.tex:8). -/
def Sym.apply (Θ : Sym R) (x : Pt R) : Pt R :=
  fun k => Θ.sgn k * x (Θ.perm.symm k) + Θ.shift k

/-- The image of the link `(x,i)`, as a positively oriented link together with `true` if the
orientation is kept. The link from `x` to `x+e_i` goes to the link from `Θx` to `Θx ± e_j`,
`j = perm i`; if the sign is `-1`, this is the link `(Θx - e_j, j)` traversed backwards (sections/07-large.tex:6-8). -/
def Sym.applyLink (Θ : Sym R) (e : Link R) : Link R × Bool :=
  let j := Θ.perm e.2
  if Θ.flip j then ((Θ.apply e.1 - unit j, j), false) else ((Θ.apply e.1, j), true)

/-- The field `U^Θ` with `U^Θ(x → x') = U(Θx → Θx')` (sections/07-large.tex:8), with
`U(x' → x) = U(x → x')⁻¹` (sections/07-large.tex:6). -/
def Sym.pull {G : Type} [Group G] (Θ : Sym R) (U : Link R → G) : Link R → G :=
  fun e => if (Θ.applyLink e).2 then U (Θ.applyLink e).1 else (U (Θ.applyLink e).1)⁻¹

/-- The lift of a symmetry of the coarse torus to the fine torus of side `Lf = b Lc`: the same
signed permutation, the shift multiplied by `b`. These are the symmetries of the fine torus "which
map the points of the coarse torus to themselves" (sections/02-construction.tex:22). -/
def Sym.lift {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (Θ : Sym (Torus Lc)) :
    Sym (Torus Lf) :=
  ⟨Θ.perm, Θ.flip, coarsePt h Θ.shift⟩

/-- The reflection `x₄ ↦ -x₄` of `ℤ⁴` (sections/05-proofs.tex:143, "the reflection $x_4\mapsto-x_4$"). -/
def reflect4 : Sym ℤ := ⟨1, fun k => decide (k = 3), 0⟩

end YMFlow
