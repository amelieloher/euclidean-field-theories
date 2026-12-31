module

public import SigmaModel.Defs.Moves.Selectors
public import SigmaModel.Defs.Moves.Match

/-!
# u.cpt.marked-candidates (P2:L1708–1712, L1750–1754, L1769)
One candidate from a finite set with uniform probability. Shared by the flows, the
replacements and the noise moves, so by all n ≥ 3.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.Compact

noncomputable section

variable {X Y B : Type*} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}

/-- One of finitely many marked rules with uniform probability, on a common patch.
P2:L1708–1712. The pass is one, as for a selector. -/
def MoveRule.mixture {I : Type} [Fintype I] (centre : B) (patch : Finset B)
    (s : I → MoveRule X Y B block obs n) : MoveRule X Y B block obs n where
  Mark := Σ i, (s i).Mark
  markTopology := inferInstance
  markMeasurable := inferInstance
  reference := (Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, (s i).reference.map (Sigma.mk i)
  kind m := (s m.1).kind m.2
  centre := centre
  moving := Finset.univ.biUnion fun i => (s i).moving
  patch := patch
  pass _ := 1
  fail z := (s z.2.1).fail (z.1, z.2.2)
  fineMap m := (s m.1).fineMap m.2
  fibreMap m := (s m.1).fibreMap m.2
  path m := (s m.1).path m.2

/-- One rule is carried to another by a symmetry of the torus: the conclusion of
`SymmetricRules`. P2:L1769. -/
def RuleCarried {X Y : Type*} {R n : ℕ} [NeZero R] {block : X → Site R R} {obs : Y → Site R R}
    (σ : Site R R ≃ Site R R) (f : X ≃ X) (h : Y ≃ Y) (paths : Bool)
    (j j' : MoveRule X Y (Site R R) block obs n) : Prop :=
  let act := fun r : Config X n × Config Y n => (r.1 ∘ f.symm, r.2 ∘ h.symm)
  j'.patch = j.patch.map σ.toEmbedding ∧ j'.moving = j.moving.map σ.toEmbedding ∧
  ∃ e : j.Mark ≃ₜ j'.Mark, MeasurePreserving e j.reference j'.reference ∧
    (∀ mark, j'.kind (e mark) = j.kind mark) ∧
    ∀ r, j'.pass (act r) = j.pass r ∧
      ∀ mark, j'.fail (act r, e mark) = j.fail (r, mark) ∧
        j'.map (e mark) (act r) = act (j.map mark r) ∧
        (paths = true → ∀ t, 0 ≤ t → t ≤ 1 → j'.path (e mark) t (act r) = act (j.path mark t r))

/-- A selector which moves a set near one site, with constants that do not depend on b. -/
def MoveRule.IsCandidate {X Y : Type*} [Fintype X] [Fintype Y] {M n : ℕ} [NeZero M]
    {block : X → Site M M} {obs : Y → Site M M} (j : MoveRule X Y (Site M M) block obs n)
    (B : ℝ) (y : Site M M) (k D : ℕ) : Prop :=
  j.IsSelector ∧ j.Local ∧ j.BlockMaps ∧ j.RotationEquivariant ∧ j.SmoothMaps B ∧
  j.WeightBounds 1 B ∧ y ∈ j.moving ∧ j.moving ⊆ ball y k ∧ j.patch ⊆ ball y D

end
end SigmaModel.Compact
