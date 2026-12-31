module

public import SigmaModel.Defs.Moves.Match

/-! u.cpt.mark-mass, u.cpt.running (P2:L1686–1760). Selector and ratio carriers. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.Compact

noncomputable section

/-- The same centres, patches and cutoffs with trivial passes. -/
def PassData.stencil {X Y B J : Type*} [DecidableEq B] {n : ℕ} (q : PassData X Y B J n) :
    PassData X Y B J n := { q with pass := fun _ _ => 1 }

/-- The mass m_j of P2:L1752. -/
def MoveRule.mass {X Y B : Type*} [DecidableEq B] {block : X → B} {obsBlock : Y → B} {n : ℕ}
    (j : MoveRule X Y B block obsBlock n) (r : j.State) : ℝ :=
  ∫ mark, j.fail (r, mark) ∂j.reference

/-- Regular compact marks with a probability law, measurable maps, and nonnegative weights. -/
def MoveRule.IsSelector {X Y B : Type*} [DecidableEq B] {block : X → B} {obsBlock : Y → B}
    {n : ℕ} (j : MoveRule X Y B block obsBlock n) : Prop :=
  (∀ r, j.pass r = 1) ∧ IsProbabilityMeasure j.reference ∧ BorelSpace j.Mark ∧
    j.MarkRegular ∧ Measurable j.fail ∧
    Measurable (fun r : j.Mark × j.State => j.map r.1 r.2) ∧
    Measurable (fun r : j.Mark × j.State => (j.map r.1).symm r.2) ∧
    Measurable (fun r : j.Mark × ℝ × j.State => j.path r.1 r.2.1 r.2.2) ∧
    ∀ z, 0 ≤ j.fail z

/-- The failure density and the extended pass of P2:L1756–1758 for prescribed passes P θ. -/
def MoveRule.normalised {X Y B : Type*} [DecidableEq B] {block : X → B} {obsBlock : Y → B}
    {n : ℕ} (j : MoveRule X Y B block obsBlock n) (M : ℝ → ℝ) (P : ℝ → j.State → ℝ) :
    j.RatioFamily where
  passAt θ r := 1 - (1 - P θ r) * j.mass r / M (j.mass r)
  failAt θ z := (1 - P θ z.1) * j.fail z / M (j.mass z.1)

/-- Prescribed passes with all jets continuous in the trial ratio. P2:L1760. -/
def PassRatioRegular {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (P : ℝ → Config X n × Config Y n → ℝ) (b C : ℝ) : Prop :=
  (∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, (∀ r, 0 ≤ P θ r ∧ P θ r ≤ 1) ∧
    smoothBound (P θ ∘ splitState) 9 (C * b ^ C)) ∧
  (∀ m : ℕ, ∃ D : ℝ, ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, smoothBound (P θ ∘ splitState) m D) ∧
  ∀ (m : ℕ) (r : Config (X ⊕ Y) n), ContinuousOn (fun θ =>
    iteratedFDeriv ℝ m (normalizedExtension (P θ ∘ splitState)) (fun x => (r x : Amb n)))
      (Set.Icc (1 / 2 : ℝ) 2)

/-- The certificate of every supported mark at a field in the chart, P2:L1686–1706.
The radius kf and the drop c₀ do not depend on the switch radius Dsw. -/
def MoveRule.SpinMoves {N : ℕ} [NeZero N] {Y B : Type*} [DecidableEq B] {block : Site N N → B}
    {obs : Y → B} {n : ℕ} (j : MoveRule (Site N N) Y B block obs n) (d : Tests)
    (U : Config (Site N N) n → ℝ) (kf Dsw : ℕ) (c₀ : ℝ) (paths : Bool) : Prop :=
  ∀ r mark, (r, mark) ∈ j.support → r.1 ∈ chart d.τ → j.kind mark ≠ .noise →
    ∃ y : Site N N, block y ∈ j.moving ∧
      SpinCertificate d U kf Dsw c₀ y r.1 (j.map mark r).1 ∧
      (paths = true → PathRise d r.1 (fun t => (j.path mark t r).1))

end
end SigmaModel.Compact
