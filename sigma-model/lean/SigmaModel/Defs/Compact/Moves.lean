module

public import SigmaModel.Defs.Compact.Law

/-!
# d.cpt.moves (P2:L1482–1506, L1515–1536, L1708–1722)

Fixed reference mark spaces, joint endpoint maps with explicit inverses, moving
sets and dependence patches. Rules and their estimates are constructed in the
next part. The initial and final states can use a singleton observation fibre.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Compact

noncomputable section

/-- Triangular marked map: the fine part ignores the observation input. -/
def triangular {X V : Type*} (f : X ≃ X) (g : X → V ≃ V) : X × V ≃ X × V where
  toFun r := (f r.1, g r.1 r.2)
  invFun r := (f.symm r.1, (g (f.symm r.1)).symm r.2)
  left_inv := by intro r; simp
  right_inv := by intro r; simp

/-- Type and geometric support are included in the mark. -/
inductive MoveKind
  | flow
  | replacement
  | noise
  deriving DecidableEq

/-- A reference mark space can depend on the test label, never on the state.
Marks are tagged by candidate offsets; repeated candidates are distinct marks. -/
structure MoveRule (X Y B : Type*) [DecidableEq B]
    (block : X → B) (obsBlock : Y → B) (n : ℕ) where
  Mark : Type
  markTopology : TopologicalSpace Mark
  markMeasurable : MeasurableSpace Mark
  reference : Measure Mark
  kind : Mark → MoveKind
  centre : B
  moving : Finset B
  patch : Finset B
  pass : Config X n × Config Y n → ℝ
  fail : (Config X n × Config Y n) × Mark → ℝ
  fineMap : Mark → Config X n ≃ Config X n
  fibreMap : Mark → Config X n → Config Y n ≃ Config Y n
  path : Mark → ℝ → Config X n × Config Y n → Config X n × Config Y n

attribute [instance] MoveRule.markTopology MoveRule.markMeasurable

abbrev MoveRule.State {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (_ : MoveRule X Y B block obsBlock n) :=
  Config X n × Config Y n

def MoveRule.map {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n)
    (mark : j.Mark) : j.State ≃ j.State :=
  triangular (j.fineMap mark) (j.fibreMap mark)

def MoveRule.support {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n) :
    Set (j.State × j.Mark) :=
  closure {r | 0 < j.fail r}

def MoveRule.Normalized {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n) : Prop :=
  IsProbabilityMeasure j.reference ∧ BorelSpace j.Mark ∧
    Measurable j.pass ∧ Measurable j.fail ∧
    Measurable (fun r : j.Mark × j.State => j.map r.1 r.2) ∧
    Measurable (fun r : j.Mark × j.State => (j.map r.1).symm r.2) ∧
    Measurable (fun r : j.Mark × ℝ × j.State => j.path r.1 r.2.1 r.2.2) ∧
    (∀ r, 0 ≤ j.pass r ∧ j.pass r ≤ 1) ∧
    (∀ r, 0 ≤ j.fail r) ∧
    ∀ r, Integrable (fun mark => j.fail (r, mark)) j.reference ∧
      j.pass r + ∫ mark, j.fail (r, mark) ∂j.reference = 1

def MoveRule.Local {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n) : Prop :=
  j.moving ⊆ j.patch ∧
    (∀ r mark x, block x ∉ j.moving → (j.map mark r).1 x = r.1 x) ∧
    (∀ r mark Y, obsBlock Y ∉ j.moving → (j.map mark r).2 Y = r.2 Y) ∧
    ∀ r r' : j.State,
      (∀ x, block x ∈ j.patch → r.1 x = r'.1 x) →
      (∀ y, obsBlock y ∈ j.patch → r.2 y = r'.2 y) →
      j.pass r = j.pass r' ∧ (∀ mark, j.fail (r, mark) = j.fail (r', mark)) ∧
      (∀ mark x, block x ∈ j.moving → (j.map mark r).1 x = (j.map mark r').1 x) ∧
      ∀ mark y, obsBlock y ∈ j.moving → (j.map mark r).2 y = (j.map mark r').2 y

def adjacent {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (rules : J → MoveRule X Y B block obsBlock n)
    (j k : J) : Prop :=
  (rules j).patch ∩ (rules k).patch ≠ ∅

/-- An attempt is either an imposed/ordinary success or a marked failure. -/
abbrev Attempt {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (rules : J → MoveRule X Y B block obsBlock n) :=
  Σ j : J, Option (rules j).Mark

def attemptMap {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obsBlock n}
    (a : Attempt rules) : (Config X n × Config Y n) ≃ (Config X n × Config Y n) :=
  match a.2 with
  | none => Equiv.refl _
  | some mark => (rules a.1).map mark

def Supported {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obsBlock n}
    (a : Attempt rules) (r : Config X n × Config Y n) : Prop :=
  match a.2 with
  | none => True
  | some mark => (r, mark) ∈ (rules a.1).support

def Grid.running {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests) :
    Set (Config g.X n × Config g.Y n) :=
  {r | Ecut d.rate r.1 ≤ 6 * d.T ∧
    ∀ Y, g.noiseChord φ r.1 r.2 Y ≤ 2 * d.ν₀}

def Grid.Aincoming {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests)
    (U : Config g.X n → ℝ) (r : Config g.X n × Config g.Y n) : ℝ :=
  U r.1 + d.V r.1 + g.Wzero φ r.1 r.2 + g.Nzero φ d r.1 r.2

def endpointRunning {R n : ℕ} [NeZero R] (d : Tests) :
    Set (Config (Site R R) n) := {q | Ecut d.rate q ≤ 6 * d.T}

def spinEnergy {R n : ℕ} [NeZero R] (d : Tests) (U : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) : ℝ := U q + d.V q

/-- Explicit flow of η times the tangential projection of the constant unit vector z.
P2:L1541, L1594–1596, L1716–1720; unit length and inversion are theorem obligations. -/
def projectedFlow {n : ℕ} (η t : ℝ) (z q : Sph n) : Amb n :=
  let c := inner ℝ (z : Amb n) (q : Amb n)
  let a := η * t
  (Real.cosh a + c * Real.sinh a)⁻¹ •
    ((q : Amb n) - c • (z : Amb n) +
      (c * Real.cosh a + Real.sinh a) • (z : Amb n))

/-- The move count uses exact finite prefixes and accepts imposed successes. -/
def runState {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obsBlock n}
    (r : Config X n × Config Y n) (word : List (Attempt rules)) :
    Config X n × Config Y n :=
  word.foldl (fun z a => attemptMap a z) r

def SupportedWord {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obsBlock n}
    (r : Config X n × Config Y n) (word : List (Attempt rules)) : Prop :=
  ∀ k : Fin word.length, Supported word[k] (runState r (word.take k.val))

end
end SigmaModel.Compact
