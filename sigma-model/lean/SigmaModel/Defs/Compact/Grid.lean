module

public import SigmaModel.Defs.Scales
public import SigmaModel.Defs.Observations
public import SigmaModel.Defs.Density
public import SigmaModel.Defs.Obs.Grid

/-!
# x.cpt.grids (P2:L874–889, L961–978, L1463)

Square cut grids with a literal interval index, including regular reference grids.
The legal side conditions apply at every observation, including level zero.
-/

@[expose] public section

namespace SigmaModel
namespace Compact

noncomputable section

def top (n L : ℕ) (H β D₀ : ℝ) : ℕ :=
  ⌊(logLength n β - logLength n H - D₀) / Real.log L⌋₊

def side (L R i : ℕ) : ℕ := R / L ^ i

def referenceTerminal (mesh R J L : ℕ) : ℕ :=
  mesh * ((4 * (side L R J + 1) + mesh - 1) / mesh)

def referenceSide (L m J i : ℕ) : ℕ := m * L ^ (J - i)

/-- One observation, with the remainder distributed over the first intervals. -/
structure Grid where
  L : ℕ
  fine : ℕ
  coarse : ℕ
  fine_pos : NeZero fine
  coarse_pos : NeZero coarse

attribute [instance] Grid.fine_pos Grid.coarse_pos

abbrev Grid.X (g : Grid) := Site g.fine g.fine
abbrev Grid.Y (g : Grid) := Site g.coarse g.coarse

def Grid.remainder (g : Grid) : ℕ := g.fine - g.L * g.coarse

def Grid.Legal (g : Grid) : Prop :=
  3 ≤ g.coarse ∧ 2 ≤ g.L ∧ g.L * g.coarse ≤ g.fine ∧
    g.remainder < g.L ∧ g.remainder ≤ g.coarse

def axisStart (L r y : ℕ) : ℕ := L * y + min y r

def axisIndex (L r x : ℕ) : ℕ :=
  if x < (L + 1) * r then x / (L + 1) else (x - r) / L

def Grid.index (g : Grid) (x : g.X) : g.Y :=
  ((axisIndex g.L g.remainder x.1.val : ZMod g.coarse),
   (axisIndex g.L g.remainder x.2.val : ZMod g.coarse))

def Grid.block (g : Grid) (Y : g.Y) : Finset g.X :=
  Finset.univ.filter fun x => g.index x = Y

def Grid.width (g : Grid) (y : ℕ) : ℕ := g.L + if y < g.remainder then 1 else 0

def Grid.coord (g : Grid) (y x : ℕ) : ℝ :=
  ((x : ℝ) - axisStart g.L g.remainder y - ((g.width y : ℝ) - 1) / 2) / g.width y

def Grid.raw (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (x : g.X) : ℝ :=
  if g.index x = Y then
    φ (g.coord Y.1.val x.1.val) * φ (g.coord Y.2.val x.2.val)
  else 0

def Grid.Q (g : Grid) (φ : ℝ → ℝ) : Matrix g.Y g.X ℝ :=
  fun Y x => g.raw φ Y x / ∑ z : g.X, g.raw φ Y z

/-- Coordinate square of radius r, including wrapped squares. -/
def ball {R : ℕ} (x : Site R R) (r : ℕ) : Finset (Site R R) :=
  square (x - ((r : ZMod R), (r : ZMod R))) (2 * r + 1)

def neighbourhood {R : ℕ} [NeZero R] (A : Finset (Site R R)) (s : ℕ) :
    Finset (Site R R) :=
  Finset.univ.filter fun x => ∃ y ∈ A, siteDist x y ≤ s

def bondDistance {R : ℕ} (x : Site R R) (e : Bond R) : ℕ :=
  min (siteDist x e.1) (siteDist x e.tip)

/-- Match of graph neighbourhoods. Signed translations have no cut requirements
on unchanged axes. Cross-grid matches are translations from the smaller box. -/
structure Match {R R' : ℕ} [NeZero R] [NeZero R']
    (A : Finset (Site R R)) (A' : Finset (Site R' R')) (s : ℕ) where
  equiv : neighbourhood A s ≃ neighbourhood A' s
  changed : ∀ x : neighbourhood A s,
    (x : Site R R) ∈ A ↔ (equiv x : Site R' R') ∈ A'
  adjacency : ∀ x y, siteDist (equiv x : Site R' R') (equiv y : Site R' R') = 1 ↔
    siteDist (x : Site R R) (y : Site R R) = 1
  sign : Fin 2 → ℤ
  shift : Fin 2 → ℤ
  sign_ok : ∀ j, sign j = 1 ∨ sign j = -1
  sameGrid : Bool
  same_side : sameGrid = true → R = R'
  cross : sameGrid = false → R ≤ R' ∧ ∀ j, sign j = 1
  coordinate : ∀ x, let y := equiv x
    let a : Fin 2 → ℤ := ![(x.val.1.val : ℤ), (x.val.2.val : ℤ)]
    let b : Fin 2 → ℤ := ![(y.val.1.val : ℤ), (y.val.2.val : ℤ)]
    ∀ j, if sameGrid then b j = sign j * a j + shift j
      else (b j : ZMod R') = ((sign j * a j + shift j : ℤ) : ZMod R')
  margin : ∀ x ∈ A, ∀ j : Fin 2,
    sameGrid = false ∨ sign j ≠ 1 ∨ shift j ≠ 0 →
      let a : Fin 2 → ℕ := ![x.1.val, x.2.val]
      s + 1 ≤ a j ∧ a j + s + 2 ≤ R
  target_margin : ∀ y ∈ A', ∀ j : Fin 2,
    sameGrid = true → (sign j ≠ 1 ∨ shift j ≠ 0) →
      let a : Fin 2 → ℕ := ![y.1.val, y.2.val]
      s + 1 ≤ a j ∧ a j + s + 2 ≤ R'

def Match.agree {R R' n : ℕ} [NeZero R] [NeZero R']
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ}
    (m : Match A A' s) (q : Config (Site R R) n) (q' : Config (Site R' R') n) : Prop :=
  ∀ x : neighbourhood A s, q x = q' (m.equiv x)

/-- Periodic repetition of the unequal intervals on the infinite lattice.
Negative positions use Euclidean division, including repetitions across the cut. -/
def Grid.liftAxis (g : Grid) (x : ℤ) : ℤ :=
  (x / (g.fine : ℤ)) * g.coarse +
    axisIndex g.L g.remainder (x % (g.fine : ℤ)).toNat

def Grid.liftIndex (g : Grid) (x : Lattice) : Lattice := fun j => g.liftAxis (x j)

def Grid.liftQ (g : Grid) (φ : ℝ → ℝ) (Y x : Lattice) : ℝ :=
  if g.liftIndex x = Y then
    g.Q φ ((Y 0 : ZMod g.coarse), (Y 1 : ZMod g.coarse))
      ((x 0 : ZMod g.fine), (x 1 : ZMod g.fine))
  else 0

end
end Compact
end SigmaModel
