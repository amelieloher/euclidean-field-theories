module

public import SigmaModel.Defs.Moves.Families

/-!
# u.cpt.local-drop-test, p.cpt.moves (P2:L1708–1714, L1726–1769)

The correspondence of local marked rules on matching neighbourhoods.
It transports individual marks, not just their integrated failure masses.
-/

@[expose] public section

open MeasureTheory
namespace SigmaModel.Compact

noncomputable section

/-- Fine and observation label correspondences above a match of block patches. -/
structure RulePatchMap {X Y X' Y' : Type*} {R R' : ℕ} [NeZero R] [NeZero R']
    (block : X → Site R R) (obs : Y → Site R R)
    (block' : X' → Site R' R') (obs' : Y' → Site R' R')
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ}
    (m : Match A A' s) where
  fine : {x : X // block x ∈ neighbourhood A s} ≃
    {x : X' // block' x ∈ neighbourhood A' s}
  observation : {y : Y // obs y ∈ neighbourhood A s} ≃
    {y : Y' // obs' y ∈ neighbourhood A' s}
  fine_block : ∀ x, block' (fine x).val = (m.equiv ⟨block x.val, x.property⟩).val
  obs_block : ∀ y, obs' (observation y).val = (m.equiv ⟨obs y.val, y.property⟩).val

def RulePatchMap.agree {X Y X' Y' : Type*} {R R' n : ℕ} [NeZero R] [NeZero R']
    {block : X → Site R R} {obs : Y → Site R R}
    {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap block obs block' obs' m)
    (r : Config X n × Config Y n) (r' : Config X' n × Config Y' n) : Prop :=
  (∀ x, r.1 x.val = r'.1 (P.fine x).val) ∧
    (∀ y, r.2 y.val = r'.2 (P.observation y).val)

/-- Exact equality of local rules on matching patches; the Mark equivalence
also transports the reference measure, including the discrete candidate weights. -/
def RulePatchMap.rulesAgree {X Y X' Y' : Type*} {R R' n : ℕ} [NeZero R] [NeZero R']
    {block : X → Site R R} {obs : Y → Site R R}
    {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap block obs block' obs' m)
    (j : MoveRule X Y (Site R R) block obs n)
    (j' : MoveRule X' Y' (Site R' R') block' obs' n) (paths : Bool) : Prop :=
  j.patch ⊆ neighbourhood A s ∧ j'.patch ⊆ neighbourhood A' s ∧
  (∀ x : neighbourhood A s, x.val ∈ j.patch ↔ (m.equiv x).val ∈ j'.patch) ∧
  (∀ x : neighbourhood A s, x.val ∈ j.moving ↔ (m.equiv x).val ∈ j'.moving) ∧
  ∃ e : j.Mark ≃ₜ j'.Mark, MeasurePreserving e j.reference j'.reference ∧
    (∀ mark, j.kind mark = j'.kind (e mark)) ∧
    ∀ r r', P.agree r r' →
      j.pass r = j'.pass r' ∧
      ∀ mark, j.fail (r, mark) = j'.fail (r', e mark) ∧
        P.agree (j.map mark r) (j'.map (e mark) r') ∧
        P.agree ((j.map mark).symm r) ((j'.map (e mark)).symm r') ∧
        (paths = true → ∀ t, 0 ≤ t → t ≤ 1 →
          P.agree (j.path mark t r) (j'.path (e mark) t r'))

/-- Fine-offset condition on the patch lift. This excludes arbitrary
permutations of the fine spins within a matched block. -/
def RulePatchMap.GridOffsets {g g' : Grid}
    {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap g.index id g'.index id m) : Prop :=
  ∀ x, ∀ j : Fin 2,
    let y := if j = 0 then (g.index x.val).1.val else (g.index x.val).2.val
    let z := if j = 0 then x.val.1.val else x.val.2.val
    let y' := if j = 0 then (g'.index (P.fine x).val).1.val
      else (g'.index (P.fine x).val).2.val
    let z' := if j = 0 then (P.fine x).val.1.val else (P.fine x).val.2.val
    g.width y = g'.width y' ∧
    if m.sign j = 1 then
      z - axisStart g.L g.remainder y = z' - axisStart g'.L g'.remainder y'
    else
      (z - axisStart g.L g.remainder y) +
        (z' - axisStart g'.L g'.remainder y') + 1 = g.width y

/-- Generators of the symmetries of a whole torus, including wrapped translations. -/
def TorusSymmetry {R : ℕ} (σ : Site R R ≃ Site R R) : Prop :=
  (∃ a, ∀ x, σ x = x + a) ∨ (∀ x, σ x = (-x.1, x.2)) ∨ (∀ x, σ x = (x.2, x.1))

/-- Generators of the symmetries of the reference grid on blocks and fine sites, as in
`Grid.ReferenceCentres`. -/
def Grid.Symmetry (g : Grid) (σ : g.Y ≃ g.Y) (f : g.X ≃ g.X) : Prop :=
  (∃ a : g.Y, (∀ Y, σ Y = Y + a) ∧
    ∀ x, f x = x + ((g.L * a.1.val : ZMod g.fine), (g.L * a.2.val : ZMod g.fine))) ∨
  ((∀ Y, σ Y = (-Y.1, Y.2)) ∧ ∀ x, f x = ((g.L : ZMod g.fine) - 1 - x.1, x.2)) ∨
  ((∀ Y, σ Y = (Y.2, Y.1)) ∧ ∀ x, f x = (x.2, x.1))

/-- The rules commute with one symmetry of the whole torus. P2:L1769, L1864, L2993.
This gives the field `mark` and the last clauses of `Hist.StepSymmetry.Valid`; matches with cut
margins do not cover wrapped translations or the exchange of the axes. -/
def SymmetricRules {X Y J : Type*} {R n : ℕ} [NeZero R]
    {block : X → Site R R} {obs : Y → Site R R}
    (p : PassData X Y (Site R R) J n) (paths : Bool)
    (rules : J → MoveRule X Y (Site R R) block obs n)
    (σ : Site R R ≃ Site R R) (f : X ≃ X) (h : Y ≃ Y) : Prop :=
  let act := fun r : Config X n × Config Y n => (r.1 ∘ f.symm, r.2 ∘ h.symm)
  ∀ j j', p.patch j' = (p.patch j).map σ.toEmbedding →
    (∀ r, p.pass j' (act r) = p.pass j r) →
    (rules j').patch = (rules j).patch.map σ.toEmbedding ∧
    (rules j').moving = (rules j).moving.map σ.toEmbedding ∧
    ∃ e : (rules j).Mark ≃ₜ (rules j').Mark,
      MeasurePreserving e (rules j).reference (rules j').reference ∧
      (∀ mark, (rules j').kind (e mark) = (rules j).kind mark) ∧
      ∀ r, (rules j').pass (act r) = (rules j).pass r ∧
        ∀ mark, (rules j').fail (act r, e mark) = (rules j).fail (r, mark) ∧
          (rules j').map (e mark) (act r) = act ((rules j).map mark r) ∧
          (paths = true → ∀ t, 0 ≤ t → t ≤ 1 →
            (rules j').path (e mark) t (act r) = act ((rules j).path mark t r))

end
end SigmaModel.Compact
