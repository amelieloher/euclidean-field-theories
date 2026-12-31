module

public import SigmaModel.Defs.Compact.Energy

/-!
# u.cpt.chord-transfer, l.cpt.tests/allocate (P2:L1120–1166)

Incoming bond and noise labels, nonnegative allocation coefficients and the
individual pass factors, including the reserved outgoing bond tests.
-/

@[expose] public section

namespace SigmaModel.Compact

noncomputable section

abbrev Grid.InputChord (g : Grid) := Bond g.fine ⊕ g.Y

def Grid.inputChord {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (q : Config g.X n) (V : Config g.Y n) : g.InputChord → ℝ
  | .inl e => chord q e
  | .inr Y => g.noiseChord φ q V Y

def Grid.inputScale (g : Grid) (d : Tests) : g.InputChord → ℝ
  | .inl _ => 1
  | .inr _ => d.h

def Grid.inputDistance (g : Grid) (j : g.InputChord) (e : Bond g.coarse) : ℕ :=
  match j with
  | .inl f => min (bondDistance (g.index f.1) e) (bondDistance (g.index f.tip) e)
  | .inr Y => bondDistance Y e

def Grid.aCoeff (g : Grid) (Cstar cstar CL cL τ : ℝ) (M : ℕ)
    (j : g.InputChord) (e : Bond g.coarse) : ℝ :=
  let l := g.inputDistance j e
  if l ≤ M then match j with
    | .inl _ => Cstar * (g.L : ℝ) ^ (-9 / 10 : ℝ) * Real.exp (-cstar * l) +
        CL * τ * Real.exp (-cL * l)
    | .inr _ => CL * Real.exp (-cL * l)
  else 0

def Grid.bCoeff (g : Grid) (φ : ℝ → ℝ) (C : ℝ) (j : g.InputChord) (x : g.X) : ℝ :=
  match j with
  | .inl e => if x = e.1 ∨ x = e.tip then 1 else 0
  | .inr Y => C * g.Q φ Y x

structure Allocation (g : Grid) where
  a : g.InputChord → Bond g.coarse → ℝ
  b : g.InputChord → g.X → ℝ
  H : g.InputChord → Bond g.coarse → ℝ
  J : g.InputChord → g.X → ℝ

def Allocation.Bounds {g : Grid} (A : Allocation g) : Prop :=
  (∀ j e, 0 ≤ A.a j e ∧ 0 ≤ A.H j e) ∧
  (∀ j x, 0 ≤ A.b j x ∧ 0 ≤ A.J j x) ∧
  (∀ e, ∑ j, A.H j e ≤ 1 / 4) ∧ (∀ x, ∑ j, A.J j x ≤ 1 / 2)

def Grid.TestLabel (g : Grid) :=
  g.InputChord ⊕ (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X)

instance (g : Grid) : Fintype g.TestLabel := by unfold Grid.TestLabel; infer_instance
noncomputable instance (g : Grid) : DecidableEq g.TestLabel := Classical.decEq _

def Allocation.pass {g : Grid} {n : ℕ} (A : Allocation g)
    (φ : ℝ → ℝ) (d : Tests) (b θ : ℝ) (q : Config g.X n) (V : Config g.Y n)
    (S : Config g.X n) : g.TestLabel → ℝ :=
  let B := fun e : Bond g.coarse => d.B d.δ (chord V e)
  let D := fun x => d.B (d.kpen * d.δ) (residualChord q S x)
  fun j => match j with
  | .inl j => Real.exp (-b * d.ζ * ((∑ e, A.H j e * B e) + (∑ x, A.J j x * D x) -
      d.B (g.inputScale d j * d.δ) (g.inputChord φ q V j)))
  | .inr (.inl (.inl e)) => Real.exp (-b * d.ζ * B e / 4)
  | .inr (.inl (.inr (.inl e))) =>
      Real.exp (-b * d.ζ * (θ - 1 / 4 - ∑ j, A.H j e) * B e)
  | .inr (.inl (.inr (.inr x))) => Real.exp (-b * d.ζ * (1 - ∑ j, A.J j x) * D x)
  | .inr (.inr (.inl Y)) => d.χ V Y
  | .inr (.inr (.inr x)) => d.ξ (residualChord q S x)

def Allocation.Dominates {g : Grid} {n : ℕ} (A : Allocation g)
    (φ : ℝ → ℝ) (d : Tests) (q : Config g.X n) (V : Config g.Y n)
    (S : Config g.X n) : Prop :=
  ∀ j, d.B (g.inputScale d j * d.δ) (g.inputChord φ q V j) ≤
    (∑ e, A.H j e * d.B d.δ (chord V e)) +
    ∑ x, A.J j x * d.B (d.kpen * d.δ) (residualChord q S x)

/-- The coefficients in P2:L1136–1138, with one common Jensen constant. -/
def Allocation.literal (g : Grid) (d : Tests) (C : ℝ)
    (a : g.InputChord → Bond g.coarse → ℝ) (b : g.InputChord → g.X → ℝ) :
    Allocation g where
  a := a
  b := b
  H j e := C * g.inputScale d j ^ (-1 / 4 : ℝ) *
    (∑ f, a j f) ^ (3 / 2 : ℝ) * a j e
  J j x := C * g.inputScale d j ^ (-1 / 4 : ℝ) * d.kpen ^ (1 / 4 : ℝ) *
    (∑ y, b j y) ^ (3 / 2 : ℝ) * b j x

/-- Dependency blocks of each pass. The moving rule later enlarges these sets
by its moving blocks and the incoming cutoffs which meet them. -/
def Grid.testPatch (g : Grid) (A : Allocation g) (j₀ rcut : ℕ)
    (a : g.TestLabel) : Finset g.Y := by
  classical
  exact match a with
  | .inl j =>
    (Finset.univ.filter fun Y => ∃ e : Bond g.coarse,
      A.H j e ≠ 0 ∧ (Y = e.1 ∨ Y = e.tip)) ∪
    (Finset.univ.filter fun Y => ∃ x : g.X,
      A.b j x ≠ 0 ∧ Y ∈ ball (g.index x) j₀)
  | .inr (.inl (.inl e)) => {e.1, e.tip}
  | .inr (.inl (.inr (.inl e))) => {e.1, e.tip}
  | .inr (.inl (.inr (.inr x))) => ball (g.index x) j₀
  | .inr (.inr (.inl Y)) => ball Y (rcut + 1)
  | .inr (.inr (.inr x)) => ball (g.index x) j₀

def Grid.testCentre (g : Grid) : g.TestLabel → g.Y
  | .inl (.inl e) => g.index e.1
  | .inl (.inr Y) => Y
  | .inr (.inl (.inl e)) => e.1
  | .inr (.inl (.inr (.inl e))) => e.1
  | .inr (.inl (.inr (.inr x))) => g.index x
  | .inr (.inr (.inl Y)) => Y
  | .inr (.inr (.inr x)) => g.index x

/-- The interpolation with one outside the local chart, P2:L1166. -/
def extendPass (guard raw : ℝ) : ℝ := 1 - guard + guard * raw

end

/-- Common radius, in blocks, of the domains on which a pass is extended. -/
def passRadius (M j₀ rcut : ℕ) : ℕ := 9 * (M + j₀ + rcut + 1)

/-- The blocks from which a patch is enlarged: both ends of each bond (P2:L1769). -/
def Grid.testEnds (g : Grid) : g.TestLabel → Finset g.Y
  | .inl (.inl e) => {g.index e.1, g.index e.tip}
  | .inl (.inr Y) => {Y}
  | .inr (.inl (.inl e)) => {e.1, e.tip}
  | .inr (.inl (.inr (.inl e))) => {e.1, e.tip}
  | .inr (.inl (.inr (.inr x))) => {g.index x}
  | .inr (.inr (.inl Y)) => {Y}
  | .inr (.inr (.inr x)) => {g.index x}

def Grid.guardPatch (g : Grid) (r : ℕ) (j : g.TestLabel) : Finset g.Y :=
  (g.testEnds j).biUnion fun Y => ball Y r

/-- The smooth guard of P2:L1166 on the squares of radius r about the ends of the label:
one for coarse chords up to τ/4 and block means at least 3/4, zero as soon as one chord
there reaches τ/2 or one mean there is at most 1/2. -/
noncomputable def Grid.passGuard {n : ℕ} (g : Grid) (φ : ℝ → ℝ) {τ : ℝ}
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (j : g.TestLabel) (q : Config g.X n) (V : Config g.Y n) : ℝ := by
  classical
  exact (∏ e : Bond g.coarse,
      if e.1 ∈ g.guardPatch r j ∧ e.tip ∈ g.guardPatch r j then cτ.f (chord V e) else 1) *
    ∏ Y ∈ g.guardPatch r j, cm.f (1 - ‖g.mean φ q Y‖)

/-- The pass probabilities extended to the full product (P2:L1166): one literal function
of the grid, the centres and the two guard profiles. -/
noncomputable def Allocation.extendedPass {g : Grid} {n : ℕ} (A : Allocation g)
    (φ : ℝ → ℝ) (d : Tests) (cτ : PassProfile (d.τ / 4) (d.τ / 2))
    (cm : PassProfile (1 / 4) (1 / 2)) (r : ℕ) (b θ : ℝ)
    (S : Config g.Y n → Config g.X n) (j : g.TestLabel)
    (q : Config g.X n) (V : Config g.Y n) : ℝ :=
  extendPass (g.passGuard φ cτ cm r j q V) (A.pass φ d b θ q V (S V) j)

end SigmaModel.Compact
