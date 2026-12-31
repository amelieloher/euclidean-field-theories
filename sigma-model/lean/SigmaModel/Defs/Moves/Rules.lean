module

public import SigmaModel.Defs.Compact.Moves

/-!
# d.cpt.moves, p.cpt.moves, p.cpt.descent, l.cpt.count (P2:L1493–1536)

Certificates for the existing marked rule, including its dependence within each block,
the area Jacobian, partial paths, and supported words with imposed successes.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff
namespace SigmaModel.Compact

noncomputable section

def joinState {X Y : Type*} {n : ℕ} (r : Config X n × Config Y n) :
    Config (X ⊕ Y) n := Sum.elim r.1 r.2

def splitState {X Y : Type*} {n : ℕ} (r : Config (X ⊕ Y) n) :
    Config X n × Config Y n := (r ∘ Sum.inl, r ∘ Sum.inr)

/-- Use the radial lift of a sphere-product map to read its tangent area Jacobian.
The radial directions have multiplier one. Only nonzero arguments are used. -/
def radialMap {X : Type*} {n : ℕ} (F : Config X n → Config X n)
    (v : X → Amb n) : X → Amb n :=
  fun x => ‖v x‖ • normalizedExtension (fun q => (F q x : Amb n)) v

def areaJac {X : Type*} [Fintype X] {n : ℕ}
    (F : Config X n → Config X n) (q : Config X n) : ℝ :=
  |LinearMap.det (fderiv ℝ (radialMap F) (fun x => (q x : Amb n))).toLinearMap|

def stateMap {X Y : Type*} {n : ℕ}
    (F : Config X n × Config Y n → Config X n × Config Y n)
    (r : Config (X ⊕ Y) n) : Config (X ⊕ Y) n :=
  joinState (F (splitState r))

/-- Smoothness at each fixed volume and a bound on the indicated jet.
The uniform jet bound is read on unit spin configurations. -/
def smoothBound {X E : Type*} [Fintype X] {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Config X n → E) (m : ℕ) (C : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart Set.univ) ∧
    ∀ (q : Config X n) (k : ℕ), k ≤ m →
      ‖iteratedFDeriv ℝ k (normalizedExtension F) (fun x => (q x : Amb n))‖ ≤ C

/-- The same block controls its output, also for the inverse map.
P2:L1722, L2116–2119, L2232–2235. -/
def Blockwise {X Y B : Type*} {n : ℕ} (block : X → B) (obsBlock : Y → B)
    (F : Config X n × Config Y n → Config X n × Config Y n) : Prop :=
  ∀ o r r',
    (∀ x, block x = o → r.1 x = r'.1 x) →
    (∀ y, obsBlock y = o → r.2 y = r'.2 y) →
    (∀ x, block x = o → (F r).1 x = (F r').1 x) ∧
    (∀ y, obsBlock y = o → (F r).2 y = (F r').2 y)

def MoveRule.BlockMaps {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n) : Prop :=
  ∀ mark, Blockwise block obsBlock (j.map mark) ∧
    Blockwise block obsBlock (j.map mark).symm

def MoveRule.SmoothMaps {X Y B : Type*} [Fintype X] [Fintype Y] [DecidableEq B]
    {block : X → B} {obsBlock : Y → B} {n : ℕ}
    (j : MoveRule X Y B block obsBlock n) (C : ℝ) : Prop :=
  (∀ mark,
    let F := stateMap (j.map mark)
    let Finv := stateMap (j.map mark).symm
    smoothBound (fun r x => (F r x : Amb n)) 10 C ∧
    smoothBound (fun r x => (Finv r x : Amb n)) 10 C ∧
    ∀ r, C⁻¹ ≤ areaJac F r ∧ areaJac F r ≤ C ∧
      C⁻¹ ≤ areaJac Finv r ∧ areaJac Finv r ≤ C) ∧
  ∀ m : ℕ, ∃ D : ℝ, ∀ mark,
    smoothBound (fun r x => (stateMap (j.map mark) r x : Amb n)) m D ∧
    smoothBound (fun r x => (stateMap (j.map mark).symm r x : Amb n)) m D

def MoveRule.WeightBounds {X Y B : Type*} [Fintype X] [Fintype Y] [DecidableEq B]
    {block : X → B} {obsBlock : Y → B} {n : ℕ}
    (j : MoveRule X Y B block obsBlock n) (b C : ℝ) : Prop :=
  smoothBound (j.pass ∘ splitState) 9 (C * b ^ C) ∧
    (∀ r mark, j.fail (r, mark) ≤ C) ∧
    (∀ mark, smoothBound (fun r => j.fail (splitState r, mark)) 9 (C * b ^ C)) ∧
    -- Domination of every fixed order at fixed b and volume, for history smoothing.
    ∀ k : ℕ, ∃ D : ℝ, ∀ mark,
      smoothBound (fun r => j.fail (splitState r, mark)) k D

def MoveRule.Descends {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n)
    (A : j.State → ℝ) (D : Set j.State) (c₀ : ℝ) : Prop :=
  ∀ r mark, (r, mark) ∈ j.support →
    (r ∈ D ∨ j.map mark r ∈ D) →
    r ∈ D ∧ j.map mark r ∈ D ∧ A (j.map mark r) - A r ≤ -c₀

/-- Fractional-time maps are invertible, triangular and blockwise.
The Jacobian bound is required for every fraction, including zero. -/
def MoveRule.PathMaps {X Y B : Type*} [Fintype X] [Fintype Y] [DecidableEq B]
    {block : X → B} {obsBlock : Y → B} {n : ℕ}
    (j : MoveRule X Y B block obsBlock n) (C : ℝ) : Prop :=
  (∀ mark r, j.path mark 0 r = r ∧ j.path mark 1 r = j.map mark r) ∧
  (∀ mark t, 0 ≤ t → t ≤ 1 →
    ∃ (f : Config X n ≃ Config X n) (g : Config X n → Config Y n ≃ Config Y n),
      (∀ r, j.path mark t r = triangular f g r ∧
        j.path mark (-t) r = (triangular f g).symm r ∧
        (∀ x, block x ∉ j.moving → (j.path mark t r).1 x = r.1 x) ∧
        ∀ Y, obsBlock Y ∉ j.moving → (j.path mark t r).2 Y = r.2 Y) ∧
      Blockwise block obsBlock (triangular f g) ∧
      Blockwise block obsBlock (triangular f g).symm ∧
      ContDiffOn ℝ ∞ (radialMap (stateMap (triangular f g))) (ambientChart Set.univ) ∧
      ContDiffOn ℝ ∞ (radialMap (stateMap (triangular f g).symm)) (ambientChart Set.univ) ∧
      ∀ r, areaJac (stateMap (triangular f g).symm) r ≤ C) ∧
  (∀ (mark : j.Mark) (r : j.State) (x : X ⊕ Y),
    ContDiff ℝ ∞ (fun t => (joinState (j.path mark t r) x : Amb n))) ∧
  ∀ mark r s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
    ∀ x : X ⊕ Y,
      ‖(joinState (j.path mark s r) x : Amb n) -
        (joinState (j.path mark t r) x : Amb n)‖ ≤ C * |s - t|

def MoveRule.PathDescent {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n)
    (A : j.State → ℝ) (D : Set j.State) (b C c : ℝ) : Prop :=
  ∀ r mark, (r, mark) ∈ j.support → (r ∈ D ∨ j.map mark r ∈ D) →
    ∀ t, 0 ≤ t → t ≤ 1 → j.path mark t r ∈ D ∧
      A (j.path mark t r) - A r ≤ C * b ^ (-1 / 2 : ℝ) * t - c * t ^ 2

def failureAt {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obsBlock n}
    (a : Attempt rules) : Bool := a.2.isSome

def touches {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obsBlock n}
    (o : B) (a : Attempt rules) : Bool :=
  failureAt a && decide (o ∈ (rules a.1).moving)

def resetCondition {X Y B J : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obsBlock n}
    (word : List (Attempt rules)) : Prop :=
  ∀ k l : Fin word.length, k < l → word[k].1 = word[l].1 →
    ∃ h : Fin word.length, k ≤ h ∧ h < l ∧ failureAt word[h] = true ∧
      (word[h].1 = word[k].1 ∨ adjacent rules word[h].1 word[k].1)


/-- Fixed marks and maps across the trial ratio, P2:L1760, L1815. -/
structure MoveRule.RatioFamily {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n) where
  passAt : ℝ → j.State → ℝ
  failAt : ℝ → (j.State × j.Mark) → ℝ

def MoveRule.RatioFamily.ruleAt {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} {j : MoveRule X Y B block obsBlock n}
    (P : j.RatioFamily) (θ : ℝ) : MoveRule X Y B block obsBlock n :=
  { j with pass := P.passAt θ, fail := P.failAt θ }

def MoveRule.RatioFamily.ContinuousJets {X Y B : Type*} [Fintype X] [Fintype Y]
    [DecidableEq B] {block : X → B} {obsBlock : Y → B} {n : ℕ}
    {j : MoveRule X Y B block obsBlock n} (P : j.RatioFamily) : Prop :=
  (∀ m : ℕ, ∃ D : ℝ, ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2,
    smoothBound (P.passAt θ ∘ splitState) m D ∧
      ∀ mark, smoothBound (fun r => P.failAt θ (splitState r, mark)) m D) ∧
  ∀ (m : ℕ) (r : Config (X ⊕ Y) n),
    let v := fun x => (r x : Amb n)
    ContinuousOn (fun θ =>
      iteratedFDeriv ℝ m (normalizedExtension (P.passAt θ ∘ splitState)) v)
        (Set.Icc (1 / 2 : ℝ) 2) ∧
    ∀ mark, ContinuousOn (fun θ =>
      iteratedFDeriv ℝ m (normalizedExtension (fun r => P.failAt θ (splitState r, mark))) v)
        (Set.Icc (1 / 2 : ℝ) 2)


/-- Orthogonal covariance of the actual rules, including the mark law.
P2:L1769. The mark changes by rotation of its direction or conjugation of
its rotation matrices. -/
def MoveRule.RotationEquivariant {X Y B : Type*} [DecidableEq B] {block : X → B}
    {obsBlock : Y → B} {n : ℕ} (j : MoveRule X Y B block obsBlock n) : Prop :=
  ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
    let rot := fun r : j.State => (rotConfig a r.1, rotConfig a r.2)
    ∃ e : j.Mark ≃ₜ j.Mark, MeasurePreserving e j.reference j.reference ∧
      ∀ r mark, j.pass (rot r) = j.pass r ∧
        j.kind (e mark) = j.kind mark ∧
        j.fail (rot r, e mark) = j.fail (r, mark) ∧
        j.map (e mark) (rot r) = rot (j.map mark r)


/-- Bonds meeting the moved spins have chords at most τ/8 at both ends on the closed
support, all others are unchanged. P2:L1724, used at P2:L1847 and P2:L1878. -/
def MoveRule.ChordMargin {N : ℕ} {Y B : Type*} [DecidableEq B] {block : Site N N → B}
    {obs : Y → B} {n : ℕ} (j : MoveRule (Site N N) Y B block obs n) (τ : ℝ) : Prop :=
  ∀ r mark, (r, mark) ∈ j.support → ∀ e : Bond N,
    (r.1 e.1 = (j.map mark r).1 e.1 ∧ r.1 e.tip = (j.map mark r).1 e.tip) ∨
    (chord r.1 e ≤ τ / 8 ∧ chord (j.map mark r).1 e ≤ τ / 8)

end
end SigmaModel.Compact
