module

public import SigmaModel.Proofs.Moves.InitialSelectors.Mixture

/-!
# Matches and symmetries of the mixture (P2:L1726–1738, L1769)

Two mixtures agree on a match, or are conjugate under a symmetry, if their candidates correspond
one to one and corresponding candidates agree mark by mark. `MarksAgree` and `MarksConj` are the
clauses of `RulePatchMap.rulesAgree` and `SymmetricRules` which concern the marks; the clauses
on patches and moving sets are about the mixture alone.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.MovesMixture

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

/-! ### Matches -/

/-- Corresponding marks with the same law, weights, maps and paths on matching fields. -/
@[expose] def MarksAgree {X Y X' Y' : Type*} {R R' n : ℕ} [NeZero R] [NeZero R']
    {block : X → Site R R} {obs : Y → Site R R}
    {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ}
    {m : Match A A' s} (P : RulePatchMap block obs block' obs' m)
    (j : MoveRule X Y (Site R R) block obs n)
    (j' : MoveRule X' Y' (Site R' R') block' obs' n) (paths : Bool) : Prop :=
  ∃ e : j.Mark ≃ₜ j'.Mark, MeasurePreserving e j.reference j'.reference ∧
    (∀ mark, j.kind mark = j'.kind (e mark)) ∧
    ∀ r r', P.agree r r' → ∀ mark, j.fail (r, mark) = j'.fail (r', e mark) ∧
      P.agree (j.map mark r) (j'.map (e mark) r') ∧
      P.agree ((j.map mark).symm r) ((j'.map (e mark)).symm r') ∧
      (paths = true → ∀ t, 0 ≤ t → t ≤ 1 →
        P.agree (j.path mark t r) (j'.path (e mark) t r'))

theorem rulesAgree_mixture {X Y X' Y' : Type*} {R R' n : ℕ} [NeZero R] [NeZero R']
    {block : X → Site R R} {obs : Y → Site R R}
    {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ}
    {m : Match A A' s} {P : RulePatchMap block obs block' obs' m}
    {c : ι → MoveRule X Y (Site R R) block obs n}
    {c' : ι' → MoveRule X' Y' (Site R' R') block' obs' n}
    {centre : Site R R} {moving patch : Finset (Site R R)}
    {centre' : Site R' R'} {moving' patch' : Finset (Site R' R')} {paths : Bool}
    (hp : patch ⊆ neighbourhood A s) (hp' : patch' ⊆ neighbourhood A' s)
    (hpatch : ∀ x : neighbourhood A s, x.val ∈ patch ↔ (m.equiv x).val ∈ patch')
    (hmoving : ∀ x : neighbourhood A s, x.val ∈ moving ↔ (m.equiv x).val ∈ moving')
    (hb : ∀ i, BorelSpace (c i).Mark) (hb' : ∀ i, BorelSpace (c' i).Mark)
    (σ : ι ≃ ι') (h : ∀ i, MarksAgree P (c i) (c' (σ i)) paths) :
    P.rulesAgree (mixture c centre moving patch) (mixture c' centre' moving' patch') paths := by
  choose e he hk ha using h
  refine ⟨hp, hp', hpatch, hmoving, sigmaHomeomorph σ e,
    measurePreserving_mixtureLaw (ν := fun i => (c i).reference)
      (ν' := fun i => (c' i).reference) σ e he, ?_, fun r r' hr => ⟨rfl, ?_⟩⟩
  · rintro ⟨i, z⟩
    exact hk i z
  · rintro ⟨i, z⟩
    exact ha i r r' hr z

/-! ### Symmetries -/

/-- Corresponding marks with the same law, and weights, maps and paths conjugated by `act`. -/
@[expose] def MarksConj {X Y B X' Y' B' : Type*} [DecidableEq B] [DecidableEq B']
    {block : X → B} {obs : Y → B} {block' : X' → B'} {obs' : Y' → B'} {n : ℕ}
    (act : Config X n × Config Y n → Config X' n × Config Y' n) (paths : Bool)
    (j : MoveRule X Y B block obs n) (j' : MoveRule X' Y' B' block' obs' n) : Prop :=
  ∃ e : j.Mark ≃ₜ j'.Mark, MeasurePreserving e j.reference j'.reference ∧
    (∀ mark, j'.kind (e mark) = j.kind mark) ∧
    ∀ r mark, j'.fail (act r, e mark) = j.fail (r, mark) ∧
      j'.map (e mark) (act r) = act (j.map mark r) ∧
      (paths = true → ∀ t, 0 ≤ t → t ≤ 1 →
        j'.path (e mark) t (act r) = act (j.path mark t r))

theorem marksConj_mixture {X Y B X' Y' B' : Type*} [DecidableEq B] [DecidableEq B']
    {block : X → B} {obs : Y → B} {block' : X' → B'} {obs' : Y' → B'} {n : ℕ}
    {act : Config X n × Config Y n → Config X' n × Config Y' n} {paths : Bool}
    {c : ι → MoveRule X Y B block obs n} {c' : ι' → MoveRule X' Y' B' block' obs' n}
    {centre : B} {moving patch : Finset B} {centre' : B'} {moving' patch' : Finset B'}
    (hb : ∀ i, BorelSpace (c i).Mark) (hb' : ∀ i, BorelSpace (c' i).Mark)
    (σ : ι ≃ ι') (h : ∀ i, MarksConj act paths (c i) (c' (σ i))) :
    MarksConj act paths (mixture c centre moving patch)
      (mixture c' centre' moving' patch') := by
  choose e he hk ha using h
  refine ⟨sigmaHomeomorph σ e,
    measurePreserving_mixtureLaw (ν := fun i => (c i).reference)
      (ν' := fun i => (c' i).reference) σ e he, ?_, fun r => ?_⟩
  · rintro ⟨i, z⟩
    exact hk i z
  · rintro ⟨i, z⟩
    exact ha i r z

end SigmaModel.MovesMixture
