module

public import SigmaModel.Defs.Moves.Selection
public import SigmaModel.Defs.Compact.Allocation

/-!
# p.cpt.moves, p.cpt.descent, l.cpt.count (P2:L1509–1536, L1708–1769)

Common interfaces for initial, observation and terminal stages.
All quantitative properties refer to a single family of marked rules.
-/

@[expose] public section

open MeasureTheory
namespace SigmaModel.Compact

noncomputable section

/-- The data used by the local rules: prescribed passes, test stencils, and
incoming cutoff stencils. These record support geometry even at zeros. -/
structure PassData (X Y B J : Type*) [DecidableEq B] (n : ℕ) where
  pass : J → Config X n × Config Y n → ℝ
  centre : J → B
  patch : J → Finset B
  cutoffs : Finset (Finset B)

def noObs {R : ℕ} : Empty → Site R R := Empty.elim

def initialPassData {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ) :
    PassData (Site R R) Empty (Site R R) (InitialLabel R) n where
  pass j r := d.initialPass b r.1 j
  centre j := match j with
    | .inl e => e.1
    | .inr x => x
  patch := initialPatch d
  cutoffs := ∅

def terminalPassData {R n : ℕ} [NeZero R] (d : Tests) (a₂ : ℝ)
    (cut : PassProfile 1 2) : PassData (Site R R) Empty (Site R R) (Bond R) n where
  pass e r := terminalPass d.mesh 8 a₂ cut r.1 e
  centre e := e.1
  patch e := {e.1, e.tip}
  cutoffs := Finset.univ.image fun x : Site R R => ball x (d.rcut + 1)

def Grid.movePassData {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) (A : Allocation g) (S : Config g.Y n → Config g.X n) (j₀ M : ℕ) :
    PassData g.X g.Y g.Y g.TestLabel n where
  pass j r := A.extendedPass φ d cτ cm (passRadius M j₀ d.rcut) b θ S j r.1 r.2
  centre := g.testCentre
  patch j := g.testPatch A j₀ d.rcut j ∪ g.guardPatch (passRadius M j₀ d.rcut) j
  cutoffs :=
    (Finset.univ.image fun x : g.X =>
      (ball x (d.rcut + 1)).image g.index) ∪
    (Finset.univ.image fun Y : g.Y => ({Y} : Finset g.Y))

/-- The compact candidate marks and continuous inverse maps of P2:L1708–1722.
Replacement marks record fixed proper site rotations, with the endpoint conventions
used when paths are absent (P2:L1499, L1708). -/
def MoveRule.MarkRegular {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n) : Prop :=
  CompactSpace j.Mark ∧
    Continuous (fun r : j.Mark × j.State => (j.map r.1).symm r.2) ∧
    ∀ mark, j.kind mark = .replacement →
      ∃ O : X → Amb n ≃ₗᵢ[ℝ] Amb n,
        (∀ x, LinearMap.det (O x).toLinearEquiv.toLinearMap = 1) ∧
        (∀ q x, j.fineMap mark q x = rotSpin (O x) (q x)) ∧
        ∀ r, j.path mark 0 r = r ∧ j.path mark 1 r = j.map mark r

/-- Each actual rule has the prescribed pass on running inputs.
The patch contains the entire stencil of every incoming cutoff that it can change. -/
def RuleFamily {X Y J : Type*} {R n : ℕ} [NeZero R]
    [Fintype X] [Fintype Y] [Fintype J]
    {block : X → Site R R} {obsBlock : Y → Site R R}
    (P : PassData X Y (Site R R) J n) (running : Set (Config X n × Config Y n))
    (b C : ℝ) (k D : ℕ) (rules : J → MoveRule X Y (Site R R) block obsBlock n) : Prop :=
  (∀ j, (rules j).MarkRegular) ∧
  (∀ j, (rules j).Normalized ∧ (rules j).Local ∧ (rules j).BlockMaps ∧
    (rules j).RotationEquivariant ∧
    (rules j).SmoothMaps C ∧ (rules j).WeightBounds b C ∧
    (rules j).centre = P.centre j ∧ (rules j).moving.Nonempty ∧
    (rules j).moving ⊆ ball (P.centre j) k ∧
    (rules j).patch ⊆ ball (P.centre j) D ∧ P.patch j ⊆ (rules j).patch ∧
    (∀ Q ∈ P.cutoffs, (Q ∩ (rules j).moving).Nonempty → Q ⊆ (rules j).patch) ∧
    ∀ r ∈ running, (rules j).pass r = P.pass j r) ∧
  ∀ x : Site R R, ((Finset.univ.filter fun j => x ∈ (rules j).moving).card : ℝ) ≤ C

/-- The count includes every finite prefix, and fractional times of path moves.
A failure is charged to every block in the label's possible moving set. -/
def RuleFamilyCounts {X Y B J : Type*} [DecidableEq B] [DecidableEq J]
    {block : X → B} {obsBlock : Y → B} {n : ℕ}
    (rules : J → MoveRule X Y B block obsBlock n)
    (input running : Set (Config X n × Config Y n)) (paths : Bool) (N M : ℕ) : Prop :=
  ∀ r ∈ input, ∀ word : List (Attempt rules), SupportedWord r word →
    (∀ k ≤ word.length, runState r (word.take k) ∈ running) ∧
    (∀ o, (word.filter (touches o)).length ≤ N) ∧
    (resetCondition word → ∀ j, (word.filter fun a => decide (a.1 = j)).length ≤ M) ∧
    (paths = true → ∀ k : Fin word.length, ∀ mark : (rules word[k].1).Mark,
      word[k].2 = some mark → ∀ t, 0 ≤ t → t ≤ 1 →
        (rules word[k].1).path mark t (runState r (word.take k.val)) ∈ running)

/-- Noise moves on the whole chart. P2:L1714–1722, L1847, L1959.
The means are above 3/4 there by `CompactChartMeanMargin`. A noise path fixes the fine spins. -/
def Grid.NoiseMoves {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests)
    (j : MoveRule g.X g.Y g.Y g.index id n) (noiseDrop : ℝ) (paths : Bool) : Prop :=
  ∀ r mark, (r, mark) ∈ j.support → r.1 ∈ chart d.τ →
    let r' := j.map mark r
    (∀ Y, 1 / 2 < ‖g.mean φ r'.1 Y‖) ∧
    (j.kind mark = .noise →
      r'.1 = r.1 ∧ ∃ Y ∈ j.moving,
        (g.noiseChord φ r'.1 r'.2 Y)^2 / 2 ≤
          (g.noiseChord φ r.1 r.2 Y)^2 / 2 - noiseDrop ∧
        ∀ Z ≠ Y, r'.2 Z = r.2 Z) ∧
    (∀ Y, g.noiseChord φ r'.1 r'.2 Y ≤ g.noiseChord φ r.1 r.2 Y) ∧
    (j.kind mark ≠ .noise →
      ∀ Y, g.noiseChord φ r'.1 r'.2 Y = g.noiseChord φ r.1 r.2 Y) ∧
    (paths = true → ∀ t, 0 ≤ t → t ≤ 1 →
      let rt := j.path mark t r
      (∀ Y, 1 / 2 < ‖g.mean φ rt.1 Y‖) ∧
      (j.kind mark = .noise → rt.1 = r.1) ∧
      (∀ Y, g.noiseChord φ rt.1 rt.2 Y ≤ g.noiseChord φ r.1 r.2 Y) ∧
      (j.kind mark ≠ .noise →
        ∀ Y, g.noiseChord φ rt.1 rt.2 Y = g.noiseChord φ r.1 r.2 Y))

end
end SigmaModel.Compact
