module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Statements.Drift.MapRegularity
public import SigmaModel.Defs.Step.FormalStep

/-!
# p.drift.map, L2283–2286, L2296–2308 and L2375–2408

The finite jets of the formal matching at L1937–1986 belong to Step.
The limit and coefficient extraction in these statements use the common
chart of L2248–2271.
-/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

/-- Pass the congruence from finite jets to the plane. The error hypothesis
is the finite coefficient comparison, before integration over the coarse
spin field. Absolute folds and the derivative bounds on the chart map
justify passage to the limit through degree two. -/
def DriftMapMatch.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ (L : ℕ) [NeZero L], 8 ≤ L →
    ∀ (F : FormClass) (h E c : ℝ), 0 < h → h < F.rate / 4 → 0 ≤ E → 0 < c →
    ∀ (T T' : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice)
      (κ : Lattice → ℝ) (α ζ : ℝ),
      IsForm F κ → T.K 0 = convKer κ → IsDriftJetLocal h T → IsDriftJetLocal h T' →
      (∃ r : ℝ, 0 < r ∧ ∀ t, |t| < r → IsDriftPlaneMap φ L (T.eval t) t (M t)) →
      (∀ (s : ℕ) [NeZero s], 3 ≤ s → ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
        let P := Periods.square s s
        ∀ j < 4 - m / 2,
          driftTensorNorm P.dist 0 (fun I w =>
            iteratedDeriv j (fun t => driftSquareMap φ L s (T.eval t) t m I w) 0 -
              iteratedDeriv j (fun t =>
                let r := driftCoupling α ζ t
                r * ((T'.eval (t / r)).fold P).entry m I w) 0) ≤
            ENNReal.ofReal (E * Real.exp (-c * s))) →
      DriftMapMatches M T' α ζ

/-- L2375–2408. The coefficient equations in the triangular order.
`S` is the Schur kernel of the perturbed scalar precision, and
`A` and `H` are the derivatives of D₂ and D₄. The factor 1/2 in the
last equation converts the second derivative of the full Schur path
to its coefficient of t², including the K² variation. -/
def DriftMapRecursion.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (S A₂ H₂ : ℝ → Lattice → Lattice → ℝ)
      (A₄ H₄ : ℝ → DriftTensor d Lattice 4) (H₆ : ℝ → DriftTensor d Lattice 6)
      (M : ℝ → DriftTensors d Lattice) (T' : DriftSeries d Lattice) (α ζ : ℝ),
      (∀ x y, ContDiffAt ℝ 2 (fun t => S t x y) 0 ∧
        ContDiffAt ℝ 2 (fun t => A₂ t x y) 0 ∧
        ContDiffAt ℝ 2 (fun t => H₂ t x y) 0) →
      (∀ I w, ContDiffAt ℝ 1 (fun t => A₄ t I w) 0 ∧
        ContDiffAt ℝ 1 (fun t => H₄ t I w) 0) →
      (∀ t, (M t).K = fun x y => S t x y + t * A₂ t x y + t ^ 2 * H₂ t x y) →
      (∀ t, (M t).F = fun I w => A₄ t I w + t * H₄ t I w) →
      (∀ t, (M t).G = H₆ t) →
      DriftMapMatches M T' α ζ →
      T'.K 0 = S 0 ∧
      T'.F 0 = A₄ 0 ∧
      (∀ x y, T'.K 1 x y =
        deriv (fun t => S t x y) 0 + A₂ 0 x y - α * T'.K 0 x y) ∧
      T'.G = H₆ 0 ∧
      (∀ I w, T'.F 1 I w =
        deriv (fun t => A₄ t I w) 0 + H₄ 0 I w - α * T'.F 0 I w) ∧
      ∀ x y, T'.K 2 x y =
        iteratedDeriv 2 (fun t => S t x y) 0 / 2 + deriv (fun t => A₂ t x y) 0 +
          H₂ 0 x y - ζ * T'.K 0 x y

/-- p.drift.map, L2188–2192 and L2283–2308, for the actual formal Step
sequence. `FormalTower.poly`, `FormalTower.α` and `FormalTower.ζ` are
the same objects that enter t.step. The per-origin formal matching
uses the anchor convention at L1926. The coefficient bounds identify the jets.
Their final rate comes from the map at L2410–2416. -/
def DriftFormalMap.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ →
    ∀ 𝒞 : StepClass,
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
          ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
            (ε : ℕ → EdgeCoef) (σ : ℕ → ℕ → ℝ) (K : ℝ),
            𝒯.n = d + 1 → 𝒯.grid = (fun _ => ordinaryGrid φ L) →
            𝒯.sym = Finset.univ → 𝒯.IsRegular 𝒞 κ C ε →
            (∀ i, CoefBound (𝒯.poly i) σ K) →
            ∃ (T : ℕ → DriftSeries d Lattice) (M : ℕ → ℝ → DriftTensors d Lattice),
              (∀ i, IsDriftJetLocal h (T i)) ∧
              (∀ i, (∀ j, IsDriftIsotropic ((T i).F j)) ∧ IsDriftIsotropic (T i).G) ∧
              IsDriftMapTrajectory φ L κ 𝒯.poly T M 𝒯.α 𝒯.ζ

end SigmaModel

