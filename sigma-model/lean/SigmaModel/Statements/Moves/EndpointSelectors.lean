module

public import SigmaModel.Statements.Moves.Normalization

/-! p.cpt.moves, u.cpt.mark-mass (P2:L1463–1480, L1583–1769). Endpoint selectors and passes. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

noncomputable section

/-- The prescribed passes at the two ends are smooth and local, P2:L1463–1480, L1760. -/
def CompactEndpointPasses.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : Tests, d.Valid → ∀ (cut : PassProfile 1 2) (a₂ : ℝ), 8 < a₂ →
    ∃ Cpass : ℝ, 1 ≤ Cpass ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ b : ℝ, 1 ≤ b →
      LocalPassExtension (n := n) (id : Site R R → Site R R) noObs (initialPassData d b)
        b Cpass (d.rcut + 1) ∧
      LocalPassExtension (n := n) (id : Site R R → Site R R) noObs (terminalPassData d a₂ cut)
        b Cpass 1

/-- Selectors of the first stage. The energy is explicit, so no computed increment is needed. -/
def InitialSelectors {R n : ℕ} [NeZero R] (d : Tests) (b B c₀ c mmin : ℝ) (k k₀ kf D : ℕ)
    (sel : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n) : Prop :=
  let q := (initialPassData d b : PassData (Site R R) Empty (Site R R) (InitialLabel R) n)
  (∀ j, (sel j).IsSelector ∧ (sel j).Local ∧ (sel j).BlockMaps ∧ (sel j).RotationEquivariant ∧
    (sel j).SmoothMaps B ∧ (sel j).WeightBounds b B ∧
    (sel j).centre = q.centre j ∧ (sel j).moving.Nonempty ∧
    (sel j).moving ⊆ ball (q.centre j) k ∧ (sel j).patch ⊆ ball (q.centre j) D ∧
    q.patch j ⊆ (sel j).patch ∧ ball (q.centre j) k₀ ⊆ (sel j).patch) ∧
  (∀ j, (sel j).Descends (fun r => torusEnergy 1 r.1) Set.univ c₀ ∧ (sel j).PathMaps B ∧
    (sel j).PathDescent (fun r => torusEnergy 1 r.1) Set.univ b B c ∧
    (∀ mark, (sel j).kind mark = .flow) ∧
    (∀ r mark, (r, mark) ∈ (sel j).support → ∃ y ∈ (sel j).moving,
      ∀ z ∉ ball y kf, ((sel j).map mark r).1 z = r.1 z) ∧
    ∀ r, (∃ e : Bond R, e.1 ∈ ball (q.centre j) k₀ ∧ 2 * d.δ ≤ chord r.1 e) →
      mmin ≤ (sel j).mass r) ∧
  ∀ x, ((Finset.univ.filter fun j => x ∈ (sel j).moving).card : ℝ) ≤ B

/-- P2:L1583–1604, L1708–1769 at i=-1, for every n≥3. -/
def CompactInitialSelectors.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : Tests, d.Valid →
    ∃ (B c₀ c mmin b₀ : ℝ) (k kf D : ℕ),
      1 ≤ B ∧ 0 < c₀ ∧ 0 < c ∧ 0 < mmin ∧ 1 ≤ b₀ ∧ 0 < k ∧ k ≤ D ∧
    ∀ b : ℝ, b₀ ≤ b →
    ∃ fam : (R : ℕ) → [NeZero R] →
        InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n,
      (∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R →
        InitialSelectors d b B c₀ c mmin k (d.rcut + 1) kf D (fam R) ∧
        ∀ σ : Site R R ≃ Site R R, TorusSymmetry σ →
          SymmetricRules (initialPassData d b : PassData _ _ _ _ n).stencil true (fam R) σ σ
            (Equiv.refl Empty)) ∧
      ∀ (R R' : ℕ) [NeZero R] [NeZero R'], 100 * (D + 1) ≤ R → 100 * (D + 1) ≤ R' →
        ∀ same : Bool,
          EndpointMatches (initialPassData d b : PassData _ _ _ _ n).stencil
            (initialPassData d b : PassData _ _ _ _ n).stencil D true same (fam R) (fam R')

/-- Selectors of the last stage, for n≥4 with paths and for n=3 without. -/
def TerminalSelectors {R n : ℕ} [NeZero R] (d : Tests) (U : Config (Site R R) n → ℝ)
    (cut : PassProfile 1 2) (a₂ b B c₀ cpath mmin : ℝ) (k kf D Dsw : ℕ) (paths : Bool)
    (sel : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n) : Prop :=
  let q := (terminalPassData d a₂ cut : PassData (Site R R) Empty (Site R R) (Bond R) n)
  (∀ j, (sel j).IsSelector ∧ (sel j).Local ∧ (sel j).BlockMaps ∧ (sel j).RotationEquivariant ∧
    (sel j).SmoothMaps B ∧ (sel j).WeightBounds b B ∧
    (sel j).centre = q.centre j ∧ (sel j).moving.Nonempty ∧
    (sel j).moving ⊆ ball (q.centre j) k ∧ (sel j).patch ⊆ ball (q.centre j) D ∧
    q.patch j ⊆ (sel j).patch ∧ ball (q.centre j) 1 ⊆ (sel j).patch ∧
    ∀ Q ∈ q.cutoffs, (Q ∩ (sel j).moving).Nonempty → Q ⊆ (sel j).patch) ∧
  (∀ j, (sel j).Descends (spinEnergy d U ∘ Prod.fst) {r | r.1 ∈ chart d.τ} c₀ ∧
    (sel j).ChordMargin d.τ ∧
    (paths = true → (sel j).PathMaps B ∧
      (sel j).PathDescent (spinEnergy d U ∘ Prod.fst) {r | r.1 ∈ chart d.τ} b B cpath) ∧
    (sel j).SpinMoves d U kf Dsw c₀ paths ∧
    (∀ mark, (sel j).kind mark = if paths then .flow else .replacement) ∧
    ∀ r, r.1 ∈ endpointRunning d → 2 * d.δ ≤ chord r.1 j → mmin ≤ (sel j).mass r) ∧
  ∀ x, ((Finset.univ.filter fun j => x ∈ (sel j).moving).card : ℝ) ≤ B

/-- P2:L1510–1536 at i=J. -/
def CompactTerminalSelectors.Stmt : Prop :=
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
      d.T = T → d.rate = ω → d.δ ≤ δ₀ →
    ∀ s₀ : ℕ, ∃ (c₀ cpath : ℝ) (kf : ℕ), 0 < c₀ ∧ 0 < cpath ∧
    ∀ Dsw : ℕ, ∃ (B mmin b₀ : ℝ) (k : ℕ), 1 ≤ B ∧ 0 < mmin ∧ 1 ≤ b₀ ∧ 0 < k ∧
    ∀ b : ℝ, b₀ ≤ b → let D := ⌈B * (1 + Real.log b)⌉₊
    ∀ (R' : ℕ) [NeZero R'], 100 * (D + 1) ≤ R' →
    ∀ (U' : Config (Site R' R') n → ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ),
      IsRegularEnergy τ C c U' → IsScalarHessian U' K' → IsQuadratic cstar Cstar csp K' →
      IncrementMatch true τ C agr s₀ U' U' → ReferenceSymmetry τ U' →
    ∃ sel' : Bond R' → MoveRule (Site R' R') Empty (Site R' R') id noObs n,
      TerminalSelectors d U' cut a₂ b B c₀ cpath mmin k kf D Dsw true sel' ∧
      EndpointMatches (terminalPassData d a₂ cut).stencil (terminalPassData d a₂ cut).stencil
        D true true sel' sel' ∧
      EndpointSymmetric (terminalPassData d a₂ cut).stencil true sel' ∧
    ∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R → R ≤ R' →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
      IncrementMatch true τ C agr s₀ U U → IncrementMatch false τ C agr s₀ U U' →
    ∃ sel : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n,
      TerminalSelectors d U cut a₂ b B c₀ cpath mmin k kf D Dsw true sel ∧
      EndpointMatches (terminalPassData d a₂ cut).stencil (terminalPassData d a₂ cut).stencil
        D true true sel sel ∧
      EndpointMatches (terminalPassData d a₂ cut).stencil (terminalPassData d a₂ cut).stencil
        D true false sel sel'

/-- The last stage at n=3. P2:L1651–1684, L1686–1754. -/
def CompactTerminalReplacementSelectors.Stmt : Prop :=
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
      d.T = T → d.rate = ω → d.δ ≤ δ₀ →
    ∀ s₀ : ℕ, (s₀ : ℝ) ≤ A₀ * (1 + |Real.log d.δ|) ^ D₀ →
    ∃ (c₀ : ℝ) (kf : ℕ), 0 < c₀ ∧
    ∀ Dsw : ℕ, ∃ (B mmin b₀ : ℝ) (k D : ℕ), 1 ≤ B ∧ 0 < mmin ∧ 1 ≤ b₀ ∧ 0 < k ∧ 0 < D ∧
    ∀ b : ℝ, b₀ ≤ b →
    ∀ (R' : ℕ) [NeZero R'], 100 * (D + 1) ≤ R' →
    ∀ (U' : Config (Site R' R') 3 → ℝ) (K' : Matrix (Site R' R') (Site R' R') ℝ),
      IsRegularEnergy τ C c U' → IsScalarHessian U' K' → IsQuadratic cstar Cstar csp K' →
      IncrementMatch true τ C agr s₀ U' U' → ReferenceSymmetry τ U' →
    ∃ sel' : Bond R' → MoveRule (Site R' R') Empty (Site R' R') id noObs 3,
      TerminalSelectors d U' cut a₂ b B c₀ 0 mmin k kf D Dsw false sel' ∧
      EndpointMatches (terminalPassData d a₂ cut).stencil (terminalPassData d a₂ cut).stencil
        D false true sel' sel' ∧
      EndpointSymmetric (terminalPassData d a₂ cut).stencil false sel' ∧
    ∀ (R : ℕ) [NeZero R], 100 * (D + 1) ≤ R → R ≤ R' →
    ∀ (U : Config (Site R R) 3 → ℝ) (K Kbar : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
      IsQuadratic cstar Cstar csp Kbar → SparseDefect ε csp K Kbar →
      (∀ v x y, Kbar (x + v) (y + v) = Kbar x y) →
      IncrementMatch true τ C agr s₀ U U → IncrementMatch false τ C agr s₀ U U' →
    ∃ sel : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs 3,
      TerminalSelectors d U cut a₂ b B c₀ 0 mmin k kf D Dsw false sel ∧
      EndpointMatches (terminalPassData d a₂ cut).stencil (terminalPassData d a₂ cut).stencil
        D false true sel sel ∧
      EndpointMatches (terminalPassData d a₂ cut).stencil (terminalPassData d a₂ cut).stencil
        D false false sel sel'

/-- P2:L1471–1480, L1583–1588. A failed initial test gives a selecting chord. -/
def CompactInitialSelecting.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : Tests, d.Valid →
    2 * d.δ < min d.ε (Real.sqrt (2 * d.δ)) →
    ∀ (R : ℕ) [NeZero R] (b : ℝ) (q : Config (Site R R) n) (j : InitialLabel R),
      d.initialPass b q j < 1 →
      ∃ e : Bond R, e.1 ∈ ball
        ((initialPassData d b : PassData (Site R R) Empty (Site R R) (InitialLabel R) n).centre j)
        (d.rcut + 1) ∧ 2 * d.δ ≤ chord q e

end
end SigmaModel
