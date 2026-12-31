module

public import SigmaModel.Defs.Stiff.Supply
public import SigmaModel.Statements.Stiff.Reference
public import SigmaModel.Statements.Stiff.Grids

/-!
# The parts of `CompactClockConstruction`: trajectory, centres, ratio, strip and chain
P2:L980–988, L1029–1093, L2345–2350, L2887–2940, L2976–3058.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel

noncomputable section

/-! ### Constants of one step -/

/-- The trajectory of Paper 1 with the bounds which the clock uses. The class F precedes the width,
the width precedes L, and B, ρ depend on L. Sources: `RegularSetupExists`, or `OrdinaryTower` with
`FormalBox`, for the tower and its class; `DriftFormalMap`, `DriftMapContraction`, `DriftRate`.
P2:L2978–2991. -/
def ClockTrajectory.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ →
  ∃ F : FormClass, IsForm F laplaceForm ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
  ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∃ (κ₀ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ) (polys : ℕ → PolyCoef)
    (T : ℕ → DriftSeries d Lattice) (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ)
    (B ρ : ℝ), IsFreeTower (fun _ => ordinaryGrid φ L) κ₀ C₀ ∧
      IsReferenceTrajectory φ F h L κ₀ polys T M α ζ B ρ

/-- The simultaneous centres at the constants of the rules. Sources: `CompactLocalCentres`,
`StepRegularEnergy` and `ScalarHessianMatrix` for `Incoming.Valid`. The margin of the rules may be
any number above smin. P2:L980–988, L1029–1093. -/
def ClockCentres.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ →
  ∀ c B a csp η : ℝ, 0 < c → 0 < B → 0 < a → 0 < csp → 0 < η →
  ∃ L₀ : ℕ, 1000000 < L₀ ∧ ∀ L ≥ L₀, ∀ (M : ℕ → ℝ) (M' : ℝ), (∀ m, 0 < M m) → 0 < M' →
  ∃ Cc ac τ₀ : ℝ, 0 < Cc ∧ 0 < ac ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ k τ σ : ℝ, 0 < k → 0 < τ → τ ≤ τ₀ → 0 < σ →
  ∃ δ₀ A : ℝ, 0 < δ₀ ∧ 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∃ (j smin : ℕ) (Ader : ℕ → ℝ), (∀ m, 0 < Ader m) ∧ 1000*(j+L+2) ≤ smin ∧ L^2 ≤ smin ∧
    (j : ℝ) ≤ A*(1+|Real.log δ|) ∧ (smin : ℝ) ≤ A*(1+|Real.log δ|) ∧
  ∀ r : ClockRules d, r.φ = φ → r.c = c → r.B = B → r.aPred = a → r.csp = csp → r.η = η →
    r.L = L → r.M = M → r.M' = M' → r.Cc = Cc → r.ac = ac → r.t.kpen = k → r.t.τ = τ →
    r.t.σ = σ → r.t.δ = δ → r.j = j → r.Ader = Ader → smin ≤ r.s₀ →
    r.Sizes → r.LocalTests → r.Predictions → r.Centres

/-- The common ratio. The bound of the incoming kernel which the two sources ask is taken from
the jets and the trajectory, not from r.CL; hence r.CL may be enlarged later. The weights of the
jets may be enlarged above 1, because the recurrences are linear. Sources:
`ReferenceRatioEstimate`, `ReferenceJetStep`, `ReferenceFixedPoint`, `CompactJetRecurrence`.
P2:L2995–3032. -/
def ClockRatios.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass, ∀ rate : ℝ, 0 < rate →
  ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < min (F.rate/4) (rate/8) ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
  ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
  ∀ (κ₀ : ℕ → Lattice → ℝ) (polys : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
    (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ) (B ρ : ℝ),
    IsReferenceTrajectory φ F h L κ₀ polys T M α ζ B ρ →
  ∀ Creg : ℝ, 0 < Creg →
  ∃ (e : ℕ → ℝ) (Cinc Cref : ℝ), (∀ m, 1 ≤ e m) ∧ 0 < Cinc ∧
  ∀ r : ClockRules d, r.φ = φ → r.F = F → r.h = h → r.h₁ = h → r.L = L → r.κ₀ = κ₀ → r.T = T →
    r.e = e → Cref ≤ r.CL → r.Sizes → r.Ratios Creg rate Cinc ρ

/-- The strip bound of the new level at the constants of the rules. The amplitudes precede L.
Sources: `GridStrip`, `GridPredictionComparison`, `StepRegularEnergy`, `ScalarHessianMatrix`; the
plane bounds from `Predictions` on large reference grids. P2:L2887–2940. -/
def ClockStrips.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass, ∀ c B a h η : ℝ, 0 < c → 0 < B → 0 < a → 0 < h →
    h ≤ F.rate/8 → 0 < η →
  ∃ rate₀ : ℝ, 0 < rate₀ ∧
  ∀ cK csp α : ℝ, 0 < cK → cK < min (h/4) rate₀ → 0 < csp → 8*csp < cK → 2*csp ≤ a →
    0 < α → α < min (cK/8) rate₀ →
  ∃ A E : ℝ, 0 < A ∧ 0 < E ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ d : ℕ, 2 ≤ d → ∀ r : ClockRules d, r.φ = φ → r.F = F → r.c = c → r.B = B → r.aPred = a →
    r.h = h → r.η = η → r.cK = cK → r.csp = csp → r.α = α → r.A = A → r.E = E → L₀ ≤ r.L →
    r.Sizes → r.LocalTests → r.Predictions →
  ∀ Creg rate : ℝ, 0 < Creg → Creg ≤ r.CL → 4*r.cK ≤ rate → r.Strips Creg rate

/-! ### The chain -/

/-- The geometry of all levels. Source: `CompactBufferGeometry`, and the definitions of the sides
for level zero. P2:L2976–2980. -/
def ScheduleGeometry.Stmt : Prop :=
  ∀ n L mesh : ℕ, 3 ≤ n → 2 ≤ L → IsDyadic L → 0 < mesh →
  ∀ a D₀ B c C' : ℝ, 0 < a → 0 ≤ D₀ → 0 < B → 0 < c → 0 < C' → ∀ m : ℕ,
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧ ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta n β ≤ R →
    ∃ hs : (Schedule.mk n L H β D₀ R mesh).Valid,
      ScheduleRoom (Schedule.mk n L H β D₀ R mesh) hs B c C' m

/-- A chain with the first stage of `Starts`. The other stages are arbitrary. The field `lift`
follows from the definition of `referenceLift` and the translation invariance of the reference
kernel. P2:L2817, L2890–2901, L2993. -/
def ChainStart.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ClockRules d, r.Sizes → r.LocalTests → r.Starts →
  ∃ (b₀ B₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧
  ∀ (D₀ H β : ℝ) (R : ℕ) (hs : (r.schedule D₀ H β R).Valid), b₀ ≤ β →
    ScheduleRoom (r.schedule D₀ H β R) hs B₀ 1 1 m →
    ∃ D : Chain (r.schedule D₀ H β R) hs, D.Reached r 0

/-- The chain with one more stage. The energies, kernels, laws and strength of level k+1 and the
stage k are replaced by those of `Steps`, for both grids; the others are kept. P2:L2993–3032. -/
def ChainStep.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ClockRules d, r.Sizes → r.LocalTests →
  ∀ Cinc ρ : ℝ, 0 < Cinc → r.Steps Cinc ρ →
  ∃ (b₀ B₀ c₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧ 0 < c₀ ∧
  ∀ (D₀ H β C' : ℝ) (R : ℕ) (hs : (r.schedule D₀ H β R).Valid), b₀ ≤ H → 0 < C' →
    ScheduleRoom (r.schedule D₀ H β R) hs B₀ c₀ C' m →
  ∀ k < (r.schedule D₀ H β R).J, ∀ D : Chain (r.schedule D₀ H β R) hs, D.Reached r k →
    (∀ i ≤ k, H ≤ D.b (i : ℕ)) →
    (∀ i ≤ k, D.b (i : ℕ) ≤ C' * (H + ((r.schedule D₀ H β R).J-i : ℕ))) →
    ∃ D' : Chain (r.schedule D₀ H β R) hs, D'.Reached r (k+1) ∧
      (∀ i ≤ k, D'.b (i : ℕ) = D.b (i : ℕ)) ∧
      |D'.b (k+1 : ℕ) - D.b (k : ℕ) + stiffGamma (d+1) r.L +
        stiffGamma (d+1) r.L / (2 * Real.pi * D.b (k : ℕ))| ≤
          Cinc * (ρ^k + (D.b (k : ℕ))^(-(3/2 : ℝ)))

/-- The chain with the terminal stage of `Ends`, and all fields of `Complete`: the precision and
the sparse defect from `Predictions` (at the last level on a legal grid with the same fine side),
the guards from `LocalTests` and the room, the rest from `Reached`. P2:L1463–1469, L4573–4582,
L5819–5834. -/
def ChainEnd.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ClockRules d, r.Sizes → r.LocalTests → r.Predictions → r.Ends →
  ∃ (b₀ B₀ c₀ : ℝ) (m : ℕ), 1 ≤ b₀ ∧ 0 < B₀ ∧ 0 < c₀ ∧
  ∀ (D₀ H β C' : ℝ) (R : ℕ) (hs : (r.schedule D₀ H β R).Valid), b₀ ≤ H → 0 < C' →
    ScheduleRoom (r.schedule D₀ H β R) hs B₀ c₀ C' m →
  ∀ D : Chain (r.schedule D₀ H β R) hs, D.Reached r (r.schedule D₀ H β R).J →
    (∀ i ≤ (r.schedule D₀ H β R).J, H ≤ D.b (i : ℕ)) →
    (∀ i ≤ (r.schedule D₀ H β R).J,
      D.b (i : ℕ) ≤ C' * (H + ((r.schedule D₀ H β R).J-i : ℕ))) →
    ∃ D' : Chain (r.schedule D₀ H β R) hs, D'.b = D.b ∧ D'.Complete r.toClockData

end
end SigmaModel
