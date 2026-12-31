module

public import SigmaModel.Defs.Tilt.Descent
public import SigmaModel.Defs.Tilt.Replay
public import SigmaModel.Defs.Tilt.Gain

/-!
# u.tilt.pathsum (P2:L5695–5720): paths of blocks
A path goes from a block at the coarse level `hi` down to a site at the fine level `lo`. An
ordinary step goes to a child; an exceptional step chooses a connected set of labels which
touches the block, and a site below its patches.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.Tilt

noncomputable section

variable {s : Schedule} {hs : s.Valid}

/-- The steps between the levels `lo` and `hi`. -/
def stepsIn (s : Schedule) (lo hi : Fin (s.J+1)) : Finset (Fin s.J) :=
  Finset.univ.filter fun l => lo ≤ l.castSucc ∧ l.succ ≤ hi

/-- A site at every level, and a set of labels at every step; the empty set stands for an
ordinary step. -/
abbrev BlockPath (s : Schedule) (hs : s.Valid) :=
  ((k : Fin (s.J+1)) → s.LevelSite true k) × ((l : Fin s.J) → Finset (s.grid hs true l).TestLabel)

/-- Paths between `lo` and `hi` whose exceptional sets have at most `m` labels (P2:L5695–5697,
L5713–5716). Outside this range the entries are trivial. -/
def IsPath (D : Chain s hs) (lo hi : Fin (s.J+1)) (m : ℕ) (γ : BlockPath s hs) : Prop :=
  (∀ l ∈ stepsIn s lo hi,
    letI := (D.steps true l).order
    let d := (D.steps true l).data
    (γ.2 l = ∅ ∧ (s.grid hs true l).index (γ.1 l.castSucc) = γ.1 l.succ) ∨
    (γ.2 l ∈ connectedTouching d (γ.1 l.succ) ∧ (γ.2 l).card ≤ m ∧
      γ.1 l.castSucc ∈ componentChildren d (γ.2 l))) ∧
  (∀ l ∉ stepsIn s lo hi, γ.2 l = ∅) ∧ ∀ k, ¬(lo ≤ k ∧ k ≤ hi) → γ.1 k = 0

instance : Finite (BlockPath s hs) := by
  have : ∀ k : Fin (s.J+1), NeZero (s.sideAt true k) := s.levelNeZero hs true
  infer_instance

/-- The paths which start at a given block of the level `hi`. -/
def pathsFrom (D : Chain s hs) (lo hi : Fin (s.J+1)) (m : ℕ) (y : s.LevelSite true hi) :
    Finset (BlockPath s hs) :=
  (Set.toFinite {γ | IsPath D lo hi m γ ∧ γ.1 hi = y}).toFinset

/-- The chord of the two runs at a site. -/
def chordAt {D : Chain s hs} (ω : DescentSample D) (k : Fin (s.J+1)) (y : s.LevelSite true k) :
    ℝ≥0∞ := edist ((ω.1 k).1 y) ((ω.1 k).2 y)

open Classical in
/-- The factor of one step of a path in the recurrence of the replay (P2:L5613, L5690–5693). -/
def stepWeight (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) {D : Chain s hs} (ω : DescentSample D) (l : Fin s.J)
    (γ : BlockPath s hs) : ℝ≥0∞ :=
  let g := s.grid hs true l
  letI := (D.steps true l).order
  let d := (D.steps true l).data
  if γ.2 l = ∅ then
    ENNReal.ofReal (Real.sqrt (gain g φ (ω.1 l.castSucc).1 (γ.1 l.succ) *
      gain g φ (ω.1 l.castSucc).2 (γ.1 l.succ))) *
        ENNReal.ofReal (g.Q φ (γ.1 l.succ) (γ.1 l.castSucc))
  else if γ.2 l ⊆ drawFailures d (ω.2 l) then
    ENNReal.ofReal (C^(γ.2 l).card*d.b^P) * (ω.2 l).2 (γ.2 l)
  else 0

def pathWeight (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) {D : Chain s hs} (lo hi : Fin (s.J+1))
    (ω : DescentSample D) (γ : BlockPath s hs) : ℝ≥0∞ :=
  ∏ l ∈ stepsIn s lo hi, stepWeight φ C P ω l γ

/-- The recurrence of the replay for the fields of a descent. -/
def Recurrence (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) {D : Chain s hs} (ω : DescentSample D)
    (l : Fin s.J) : Prop :=
  let g := s.grid hs true l
  letI := (D.steps true l).order
  let d := (D.steps true l).data
  ∀ y : g.Y, chordAt ω l.succ y ≤
    ENNReal.ofReal (Real.sqrt (gain g φ (ω.1 l.castSucc).1 y * gain g φ (ω.1 l.castSucc).2 y)) *
      (∑ x : g.X, ENNReal.ofReal (g.Q φ y x) * chordAt ω l.castSucc x) +
    ∑ A ∈ connectedTouching d y,
      if A ⊆ drawFailures d (ω.2 l) then
        ENNReal.ofReal (C^A.card*d.b^P) * (ω.2 l).2 A *
          ∑ x ∈ componentChildren d A, chordAt ω l.castSucc x
      else 0

/-- The sets `B k` contain the steps which start in them, if exceptional sets have at most `m`
labels. -/
def Closed (D : Chain s hs) (lo hi : Fin (s.J+1)) (m : ℕ)
    (B : (k : Fin (s.J+1)) → Set (s.LevelSite true k)) : Prop :=
  ∀ l ∈ stepsIn s lo hi,
    letI := (D.steps true l).order
    let d := (D.steps true l).data
    ∀ y ∈ B l.succ, (∀ z, (s.grid hs true l).index z = y → z ∈ B l.castSucc) ∧
      ∀ A ∈ connectedTouching d y, A.card ≤ m → ∀ z ∈ componentChildren d A, z ∈ B l.castSucc

/-- The squares of radius `d_k` about `L^k x` (P2:L5698–5703). -/
def pathBox (s : Schedule) (ρ m d₀ j : ℕ) (x : s.LevelSite true (Fin.last s.J))
    (k : Fin (s.J+1)) : Set (s.LevelSite true k) :=
  {y | ∃ a ∈ offsetBox (pathRadius s.L ρ m d₀ j (s.J-k.val)), y = placed s.L (s.J-k.val) x a}

end
end SigmaModel.Tilt
