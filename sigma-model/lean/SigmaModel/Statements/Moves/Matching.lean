module

public import SigmaModel.Defs.Moves.Match
public import SigmaModel.Statements.Moves.Construction

/-!
# u.cpt.local-drop-test, p.cpt.moves (P2:L1726–1746, L1769)

The common fine/observation patch and exact normalization of matched weights.
A shared mark equivalence records the candidate and direction correspondence.
-/

@[expose] public section

open SigmaModel.Compact MeasureTheory
namespace SigmaModel

/-- Match fine offsets over a coarse patch, including unchanged wrapped axes.
P2:L973–978, L1769. -/
def CompactMovePatchLift.Stmt : Prop :=
  ∀ (g g' : Grid), g.Legal → g'.Legal → g.L = g'.L →
    ∀ (A : Finset g.Y) (A' : Finset g'.Y) (s : ℕ)
      (m : Match A A' s),
      (m.sameGrid = true → g.fine = g'.fine) →
      (∀ Y : neighbourhood A s, ∀ j : Fin 2,
        let y := if j = 0 then Y.val.1.val else Y.val.2.val
        let y' := if j = 0 then (m.equiv Y).val.1.val else (m.equiv Y).val.2.val
        g.width y = g'.width y' ∧
        (m.sign j ≠ 1 ∨ m.shift j ≠ 0 ∨ m.sameGrid = false →
          g.remainder ≤ y ∧ g'.remainder ≤ y')) →
    ∃ P : RulePatchMap g.index id g'.index id m,
      P.GridOffsets

/-- The local input on one grid. All validity conditions remain explicit. -/
structure ObservationMoveInput (n : ℕ) where
  g : Grid
  I : Incoming g n
  A : Allocation g
  S : Config g.Y n → Config g.X n
  j₀ : ℕ
  M : ℕ

def ObservationMoveInput.Valid {n : ℕ} (a : ObservationMoveInput n)
    (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (L s₀ k₀ D : ℕ)
    (C c cstar Cstar csp agr Cpass b θ : ℝ) : Prop :=
  a.g.Legal ∧ a.g.L = L ∧ 100 * (D + 1) ≤ a.g.coarse ∧
  a.I.Valid φ d.τ C c cstar Cstar csp agr s₀ ∧
  MoveTruncation (R := a.g.fine) (n := n) d ∧
  let P := a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M
  (∀ j, P.patch j ⊆ ball (P.centre j) k₀) ∧
    LocalPassExtension a.g.index id P b Cpass k₀ ∧
    a.g.SelectingPasses φ d P k₀

abbrev ObservationMoveInput.Rules {n : ℕ} (a : ObservationMoveInput n) :=
  a.g.TestLabel → MoveRule a.g.X a.g.Y a.g.Y a.g.index id n

/-- Common observation-stage conclusion; `paths = false` is the case n=3 (P2:L1522–1526). -/
def ObservationMoveInput.Good {n : ℕ} (a : ObservationMoveInput n)
    (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ B c₀ cpath cnoise : ℝ) (k D N : ℕ) (paths : Bool) (rules : a.Rules) : Prop :=
  RuleFamily (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M) (a.g.running φ d) b B k D rules ∧
  (∀ j r, r ∈ a.g.running φ d →
    (rules j).pass r = a.A.pass φ d b θ r.1 r.2 (a.S r.2) j) ∧
  (∀ j, (rules j).Descends (a.g.Aincoming φ d a.I.U) {r | r.1 ∈ chart d.τ} c₀ ∧
    (rules j).ChordMargin d.τ ∧
    (paths = true → (rules j).PathMaps B ∧
      (rules j).PathDescent (a.g.Aincoming φ d a.I.U) {r | r.1 ∈ chart d.τ} b B cpath) ∧
    a.g.NoiseMoves φ d (rules j) cnoise paths ∧
    ∀ mark, (rules j).kind mark ≠ if paths then .replacement else .flow) ∧
  RuleFamilyCounts rules
    {r | Ecut d.rate r.1 ≤ 3 * d.T ∧ ∀ Y, a.g.noiseChord φ r.1 r.2 Y ≤ 2 * d.ν₀}
    (a.g.running φ d) paths N (⌈B * (D : ℝ)^B⌉₊)

/-- Observation-stage matching, with the flag for paths. -/
def ObservationMoveInput.Matches {n : ℕ} (a a' : ObservationMoveInput n)
    (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) (D : ℕ) (paths same : Bool) (rules : a.Rules) (rules' : a'.Rules) : Prop :=
  let p := a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M
  let p' := a'.g.movePassData φ d cτ cm b θ a'.A a'.S a'.j₀ a'.M
  ∀ (j : a.g.TestLabel) (j' : a'.g.TestLabel) (s : ℕ), 10 * (D + 1) ≤ s →
    (p.patch j).Nonempty →
    ∀ m : Match (p.patch j) (p'.patch j') s, m.sameGrid = same →
    ∀ P : RulePatchMap a.g.index id a'.g.index id m, P.GridOffsets →
      (∀ r r', P.agree r r' → p.pass j r = p'.pass j' r') →
      P.rulesAgree (rules j) (rules' j') paths

/-- The reference rules commute with block translations and the square group. -/
def ObservationMoveInput.Symmetric {n : ℕ} (a : ObservationMoveInput n)
    (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) (paths : Bool) (rules : a.Rules) : Prop :=
  ∀ (σ : a.g.Y ≃ a.g.Y) (f : a.g.X ≃ a.g.X), a.g.Symmetry σ f →
    SymmetricRules (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M) paths rules σ f σ

/-- The conclusion of the construction for one actual grid and its reference. -/
def ObservationMoveInput.ReferenceRules {n : ℕ} (ref : ObservationMoveInput n)
    (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b B c₀ cpath cnoise : ℝ) (k D N : ℕ) (paths : Bool)
    (base : ref.Rules) (ratios : ∀ j, (base j).RatioFamily) : Prop :=
  (∀ j, (ratios j).ContinuousJets) ∧
  ∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 →
    let rules := fun j => (ratios j).ruleAt θ
    ref.Good φ d cτ cm b θ B c₀ cpath cnoise k D N paths rules ∧
    ref.Matches ref φ d cτ cm b θ D paths true rules rules ∧
    ref.Symmetric φ d cτ cm b θ paths rules

def ObservationMoveInput.ActualRules {n : ℕ} (a ref : ObservationMoveInput n)
    (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b B c₀ cpath cnoise : ℝ) (k D N : ℕ) (paths : Bool)
    (baseRef : ref.Rules) (ratiosRef : ∀ j, (baseRef j).RatioFamily)
    (base : a.Rules) (ratios : ∀ j, (base j).RatioFamily) : Prop :=
  (∀ j, (ratios j).ContinuousJets) ∧
  ∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 →
    let rules := fun j => (ratios j).ruleAt θ
    let rulesRef := fun j => (ratiosRef j).ruleAt θ
    a.Good φ d cτ cm b θ B c₀ cpath cnoise k D N paths rules ∧
    a.Matches a φ d cτ cm b θ D paths true rules rules ∧
    a.Matches ref φ d cτ cm b θ D paths false rules rulesRef

/-- The observation moves for n ≥ 4 on two grids, P2:L1509–1536, L1769, L2176, L2806. -/
def CompactObservationMatchedMoves.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (L : ℕ), 10 ≤ L → ∀ C c cstar Cstar csp agr : ℝ,
      0 < C → 0 < c → 0 < cstar → 0 < Cstar → 0 < csp → 0 < agr →
    ∀ π : PassProfile 1 2, ∃ ζ₀ τ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ ζ₀ → 0 < τ → τ ≤ τ₀ →
    ∀ ν : ℝ, 0 < ν → ν < τ / 32 →
    ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ →
      d.T = T → d.rate = ω → d.ν₀ = ν → d.δ ≤ δ₀ →
    ∀ (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)),
    ∀ (s₀ k₀ : ℕ) (Cpass : ℝ), 1 ≤ Cpass →
    ∃ (B c₀ cpath cnoise b₀ : ℝ) (k N : ℕ),
      1 ≤ B ∧ 0 < c₀ ∧ 0 < cpath ∧ 0 < cnoise ∧ 1 ≤ b₀ ∧ 0 < k ∧
    ∀ b : ℝ, b₀ ≤ b → let D := ⌈B * (1 + Real.log b)⌉₊
    ∀ ref : ObservationMoveInput n,
      (∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 →
        ref.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b θ) →
      ref.g.remainder = 0 → ReferenceSymmetry τ ref.I.U →
    ∃ baseRef : ref.Rules, ∃ ratiosRef : ∀ j, (baseRef j).RatioFamily,
      ref.ReferenceRules φ d cτ cm b B c₀ cpath cnoise k D N true baseRef ratiosRef ∧
    ∀ a : ObservationMoveInput n,
      (∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 →
        a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b θ) →
      a.g.fine ≤ ref.g.fine →
      IncrementMatch false τ C agr s₀ a.I.U ref.I.U →
    ∃ base : a.Rules, ∃ ratios : ∀ j, (base j).RatioFamily,
      a.ActualRules ref φ d cτ cm b B c₀ cpath cnoise k D N true
        baseRef ratiosRef base ratios

/-- The regular stage at n=3, P2:L1508–1526, L1651–1684. The sparse constant precedes L
(P2:L961–966, L984), the polynomial bound on s₀ precedes δ₀ (P2:L986, L1669), and the patch
radius D does not depend on b (P2:L1508). No path is claimed. -/
def CompactObservationReplacementMoves.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (L : ℕ), 10 ≤ L → ∀ C c agr : ℝ, 0 < C → 0 < c → 0 < agr →
    ∀ π : PassProfile 1 2, ∃ ζ₀ τ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ ζ₀ → 0 < τ → τ ≤ τ₀ →
    ∀ ν : ℝ, 0 < ν → ν < τ / 32 →
    ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    ∀ (A₀ : ℝ) (D₀ : ℕ), 0 < A₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ →
      d.T = T → d.rate = ω → d.ν₀ = ν → d.δ ≤ δ₀ →
    ∀ (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)),
    ∀ (s₀ k₀ : ℕ) (Cpass : ℝ), (s₀ : ℝ) ≤ A₀ * (1 + |Real.log d.δ|) ^ D₀ → 1 ≤ Cpass →
    ∃ (B c₀ cnoise b₀ : ℝ) (k D N : ℕ),
      1 ≤ B ∧ 0 < c₀ ∧ 0 < cnoise ∧ 1 ≤ b₀ ∧ 0 < k ∧ 0 < D ∧
    ∀ b : ℝ, b₀ ≤ b →
    ∀ ref : ObservationMoveInput 3,
      (∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 →
        ref.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b θ) →
      ref.g.remainder = 0 → ReferenceSymmetry τ ref.I.U →
    ∃ baseRef : ref.Rules, ∃ ratiosRef : ∀ j, (baseRef j).RatioFamily,
      ref.ReferenceRules φ d cτ cm b B c₀ 0 cnoise k D N false baseRef ratiosRef ∧
    ∀ (a : ObservationMoveInput 3) (Kbar : Matrix a.g.X a.g.X ℝ),
      (∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 →
        a.Valid φ d cτ cm L s₀ k₀ D C c cstar Cstar csp agr Cpass b θ) →
      IsQuadratic cstar Cstar csp Kbar → SparseDefect ε csp a.I.K Kbar →
      (∀ v x y, Kbar (x + v) (y + v) = Kbar x y) →
      a.g.fine ≤ ref.g.fine →
      IncrementMatch false τ C agr s₀ a.I.U ref.I.U →
    ∃ base : a.Rules, ∃ ratios : ∀ j, (base j).RatioFamily,
      a.ActualRules ref φ d cτ cm b B c₀ 0 cnoise k D N false
        baseRef ratiosRef base ratios

/-- Endpoint matching, with the flag for paths. -/
def EndpointMatches {R R' n : ℕ} [NeZero R] [NeZero R']
    {J J' : Type*} (p : PassData (Site R R) Empty (Site R R) J n)
    (p' : PassData (Site R' R') Empty (Site R' R') J' n)
    (D : ℕ) (paths same : Bool)
    (rules : J → MoveRule (Site R R) Empty (Site R R) id noObs n)
    (rules' : J' → MoveRule (Site R' R') Empty (Site R' R') id noObs n) : Prop :=
  ∀ j j' s, 10 * (D + 1) ≤ s → (p.patch j).Nonempty →
    ∀ m : Match (p.patch j) (p'.patch j') s, m.sameGrid = same →
    ∀ P : RulePatchMap (id : Site R R → Site R R) noObs
        (id : Site R' R' → Site R' R') noObs m,
      (∀ r r', P.agree r r' → p.pass j r = p'.pass j' r') →
      P.rulesAgree (rules j) (rules' j') paths

/-- All symmetries of the torus act on the rules of the first and the last stage. -/
def EndpointSymmetric {R n : ℕ} [NeZero R] {J : Type*}
    (p : PassData (Site R R) Empty (Site R R) J n) (paths : Bool)
    (rules : J → MoveRule (Site R R) Empty (Site R R) id noObs n) : Prop :=
  ∀ σ : Site R R ≃ Site R R, TorusSymmetry σ →
    SymmetricRules p paths rules σ σ (Equiv.refl Empty)

def InitialRuleGood {R n : ℕ} [NeZero R] (d : Tests) (b C c₀ c : ℝ)
    (k D N M : ℕ)
    (rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n) : Prop :=
  RuleFamily (initialPassData d b) Set.univ b C k D rules ∧
  (∀ j, (rules j).Descends (fun r => torusEnergy 1 r.1) Set.univ c₀ ∧
    (rules j).PathMaps C ∧
    (rules j).PathDescent (fun r => torusEnergy 1 r.1) Set.univ b C c ∧
    ∀ mark, (rules j).kind mark = .flow) ∧
  RuleFamilyCounts rules Set.univ Set.univ true N M ∧
  EndpointSymmetric (initialPassData d b) true rules

def TerminalRuleGood {R n : ℕ} [NeZero R] (d : Tests) (U : Config (Site R R) n → ℝ)
    (cut : PassProfile 1 2) (a₂ b B c₀ cpath : ℝ) (k D N : ℕ) (paths : Bool)
    (rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n) : Prop :=
  RuleFamily (terminalPassData d a₂ cut) {r | r.1 ∈ endpointRunning d} b B k D rules ∧
  (∀ j, (rules j).Descends (spinEnergy d U ∘ Prod.fst) {r | r.1 ∈ chart d.τ} c₀ ∧
    (rules j).ChordMargin d.τ ∧
    (paths = true → (rules j).PathMaps B ∧
      (rules j).PathDescent (spinEnergy d U ∘ Prod.fst) {r | r.1 ∈ chart d.τ} b B cpath) ∧
    ∀ mark, (rules j).kind mark = if paths then .flow else .replacement) ∧
  RuleFamilyCounts rules {r | Ecut d.rate r.1 ≤ 3 * d.T}
    {r | r.1 ∈ endpointRunning d} paths N (⌈B * (D : ℝ)^B⌉₊)

/-- The initial moves on two tori. The whole-torus symmetries hold on each side. -/
def CompactInitialMatchedMoves.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : Tests, d.Valid →
    2 * d.δ < min d.ε (Real.sqrt (2 * d.δ)) →
    ∃ (C c₀ c b₀ : ℝ) (k D N M : ℕ),
      1 ≤ C ∧ 0 < c₀ ∧ 0 < c ∧ 1 ≤ b₀ ∧ 0 < k ∧ k ≤ D ∧
    ∀ b : ℝ, b₀ ≤ b →
    ∃ fam : (R : ℕ) → [NeZero R] →
        InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n,
      (∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R →
        InitialRuleGood d b C c₀ c k D N M (fam R)) ∧
      ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 100 * (D + 1) ≤ R →
        100 * (D + 1) ≤ R' →
        ∀ same : Bool,
          EndpointMatches (initialPassData d b : PassData _ _ _ _ n)
            (initialPassData d b) D true same (fam R) (fam R')

/-- The terminal moves for n ≥ 4 on two tori. -/
def CompactTerminalMatchedMoves.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ C c cstar Cstar csp agr : ℝ,
    0 < C → 0 < c → 0 < cstar → 0 < Cstar → 0 < csp → 0 < agr →
    ∀ (π cut : PassProfile 1 2) (a₂ : ℝ), 8 < a₂ →
    ∃ ζ₀ τ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ ζ₀ → 0 < τ → τ ≤ τ₀ →
    ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ →
      d.T = T → d.rate = ω → d.δ ≤ δ₀ → 2 * d.δ < 8 / (d.mesh : ℝ) →
    ∀ s₀ : ℕ, ∃ (B c₀ cpath b₀ : ℝ) (k N : ℕ),
      1 ≤ B ∧ 0 < c₀ ∧ 0 < cpath ∧ 1 ≤ b₀ ∧ 0 < k ∧
    ∀ b : ℝ, b₀ ≤ b → let D := ⌈B * (1 + Real.log b)⌉₊
    ∀ (R' : ℕ) [NeZero R'], 100 * (D + 1) ≤ R' → d.mesh ∣ R' →
    ∀ (U' : Config (Site R' R') n → ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ),
      IsRegularEnergy τ C c U' → IsScalarHessian U' K' → IsQuadratic cstar Cstar csp K' →
      IncrementMatch true τ C agr s₀ U' U' → ReferenceSymmetry τ U' →
      MoveTruncation (R := R') (n := n) d →
    ∃ rules' : Bond R' → MoveRule (Site R' R') Empty (Site R' R') id noObs n,
      TerminalRuleGood d U' cut a₂ b B c₀ cpath k D N true rules' ∧
      EndpointMatches (terminalPassData d a₂ cut) (terminalPassData d a₂ cut)
        D true true rules' rules' ∧
      EndpointSymmetric (terminalPassData d a₂ cut) true rules' ∧
    ∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R → d.mesh ≤ R → R ≤ R' →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
      IncrementMatch true τ C agr s₀ U U →
      IncrementMatch false τ C agr s₀ U U' → MoveTruncation (R := R) (n := n) d →
    ∃ rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n,
      TerminalRuleGood d U cut a₂ b B c₀ cpath k D N true rules ∧
      EndpointMatches (terminalPassData d a₂ cut) (terminalPassData d a₂ cut)
        D true true rules rules ∧
      EndpointMatches (terminalPassData d a₂ cut) (terminalPassData d a₂ cut)
        D true false rules rules'

/-- The last stage at n=3, P2:L1463–1469, L1508–1526, L1651–1684. -/
def CompactTerminalReplacementMoves.Stmt : Prop :=
  ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∃ ε : ℝ, 0 < ε ∧
    ∀ C c agr : ℝ, 0 < C → 0 < c → 0 < agr →
    ∀ (π cut : PassProfile 1 2) (a₂ : ℝ), 8 < a₂ →
    ∃ ζ₀ τ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ ζ₀ → 0 < τ → τ ≤ τ₀ →
    ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    ∀ (A₀ : ℝ) (D₀ : ℕ), 0 < A₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ →
      d.T = T → d.rate = ω → d.δ ≤ δ₀ → 2 * d.δ < 8 / (d.mesh : ℝ) →
    ∀ s₀ : ℕ, (s₀ : ℝ) ≤ A₀ * (1 + |Real.log d.δ|) ^ D₀ →
    ∃ (B c₀ b₀ : ℝ) (k D N : ℕ),
      1 ≤ B ∧ 0 < c₀ ∧ 1 ≤ b₀ ∧ 0 < k ∧ 0 < D ∧
    ∀ b : ℝ, b₀ ≤ b →
    ∀ (R' : ℕ) [NeZero R'], 100 * (D + 1) ≤ R' → d.mesh ∣ R' →
    ∀ (U' : Config (Site R' R') 3 → ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ),
      IsRegularEnergy τ C c U' → IsScalarHessian U' K' → IsQuadratic cstar Cstar csp K' →
      IncrementMatch true τ C agr s₀ U' U' → ReferenceSymmetry τ U' →
      MoveTruncation (R := R') (n := 3) d →
    ∃ rules' : Bond R' → MoveRule (Site R' R') Empty (Site R' R') id noObs 3,
      TerminalRuleGood d U' cut a₂ b B c₀ 0 k D N false rules' ∧
      EndpointMatches (terminalPassData d a₂ cut) (terminalPassData d a₂ cut)
        D false true rules' rules' ∧
      EndpointSymmetric (terminalPassData d a₂ cut) false rules' ∧
    ∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R → d.mesh ≤ R → R ≤ R' →
    ∀ (U : Config (Site R R) 3 → ℝ) (K Kbar : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
      IsQuadratic cstar Cstar csp Kbar → SparseDefect ε csp K Kbar →
      (∀ v x y, Kbar (x + v) (y + v) = Kbar x y) →
      IncrementMatch true τ C agr s₀ U U →
      IncrementMatch false τ C agr s₀ U U' → MoveTruncation (R := R) (n := 3) d →
    ∃ rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs 3,
      TerminalRuleGood d U cut a₂ b B c₀ 0 k D N false rules ∧
      EndpointMatches (terminalPassData d a₂ cut) (terminalPassData d a₂ cut)
        D false true rules rules ∧
      EndpointMatches (terminalPassData d a₂ cut) (terminalPassData d a₂ cut)
        D false false rules rules'

end SigmaModel
