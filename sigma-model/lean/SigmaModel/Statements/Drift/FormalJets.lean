module

public import SigmaModel.Statements.Drift.MapMatching

/-!
# l.drift.finite, u.s67.folding and p.drift.map
L2214–2243 and L2296–2308. This is the coefficient comparison before
integrating over the coarse spins. It closes the map congruence without
using the integrated expansion of l.drift.finite.
-/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

noncomputable section

/-- Evaluate the noise-averaged formal series at the common pole and tangent
directions. The Wick formulas eliminate the noise letters, with absolute
summability supplied by the formal coefficient estimates. -/
def driftEvalFormalOuter {d : ℕ} {X Y : Type}
    (F : Gram X Y) (v : Y → Amb d) : ℝ :=
  F.eval (legValue (EuclideanSpace.single 0 1 : Amb (d + 1))
    (fun y => WithLp.toLp 2 (Fin.cons 0 (fun i => v y i))) 0)

/-- Jets of the finite formal expression, after factoring out
`t^(m/2-1)`. Determinants independent of the output field drop out. -/
def driftFoldedFormalJets {d : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype Y] [DecidableEq Y] (I : FormalInput X Y) (t : ℝ) (m : ℕ) : DriftTensor d Y m :=
  driftDerivative (fun v => ∑ y, (
    driftEvalFormalOuter (PowerSeries.coeff m (I.energyAt y)) v +
    (if m = 2 then t * driftEvalFormalOuter (I.second y) v
      else if m = 4 then driftEvalFormalOuter (I.second y) v else 0) +
    t ^ (3 - m / 2) * driftEvalFormalOuter (I.fourth y) v))

/-- L2219–2236 and L2296–2302. The two finite common-chart computations
agree coefficient by coefficient. The finite precision inherits positivity
from the free class, so the integrability of both calculations is the
integrability of polynomial Gaussian moments. -/
def DriftFormalFoldedJets.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ (L : ℕ) [NeZero L], 8 ≤ L → IsDyadic L →
    ∀ (𝒞 : StepClass) (h : ℝ), 0 < h →
    ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
      (ε : ℕ → EdgeCoef)
      (σ : ℕ → ℕ → ℝ) (K : ℝ),
      𝒯.n = d + 1 → 𝒯.grid = (fun _ => ordinaryGrid φ L) → 𝒯.sym = Finset.univ →
      𝒯.IsRegular 𝒞 κ C ε →
      (∀ i, CoefBound (𝒯.poly i) σ K) →
      ∀ i (T : DriftSeries d Lattice), IsDriftJetLocal h T →
        IsDriftEnergyJet 𝒯.sym (κ i) (𝒯.poly i) T →
        ∀ (s : ℕ) [NeZero s], 3 ≤ s →
          let I := 𝒯.input i (𝒯.poly i) (Periods.square (L * s) (L * s))
            (Periods.square s s)
          ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
            ∀ j < 4 - m / 2, ∀ (J : Fin m → Site s s) (w : Fin m → Amb d),
              iteratedDeriv j (fun t => driftSquareMap φ L s (T.eval t) t m J w) 0 =
                iteratedDeriv j (fun t => driftFoldedFormalJets I t m J w) 0

/-- u.s67.folding, L2231–2243 and L2302. Compare the finite formal
jets with the volume-normalized output coefficients of `formalStep`.
This is the input to `DriftMapMatch`, before integrating over V. The
periodically identified arguments retain their separate occurrences. -/
def DriftFormalTorusMatch.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ (L : ℕ) [NeZero L], 8 ≤ L → IsDyadic L →
    ∀ (𝒞 : StepClass) (h : ℝ), 0 < h →
    ∀ (σ : ℕ → ℕ → ℝ) (K : ℝ), (∀ p ∈ polyOrders, 2 * h ≤ σ p.1 p.2) →
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (ε : ℕ → EdgeCoef),
      𝒯.n = d + 1 → 𝒯.grid = (fun _ => ordinaryGrid φ L) → 𝒯.sym = Finset.univ →
      𝒯.IsRegular 𝒞 κ C₀ ε →
      (∀ i, CoefBound (𝒯.poly i) σ K) →
      ∀ i (T' : DriftSeries d Lattice), IsDriftJetLocal h T' →
        IsDriftEnergyJet 𝒯.sym (κ (i + 1)) (𝒯.poly (i + 1)) T' →
        ∀ (s : ℕ) [NeZero s], 3 ≤ s →
          let P := Periods.square s s
          let I := 𝒯.input i (𝒯.poly i) (Periods.square (L * s) (L * s)) P
          ∀ m, m = 2 ∨ m = 4 ∨ m = 6 → ∀ j < 4 - m / 2,
            driftTensorNorm P.dist 0 (fun J w =>
              iteratedDeriv j (fun t => driftFoldedFormalJets I t m J w) 0 -
                iteratedDeriv j (fun t =>
                  let r := driftCoupling (𝒯.α i) (𝒯.ζ i) t
                  r * ((T'.eval (t / r)).fold P).entry m J w) 0) ≤
              ENNReal.ofReal (C * Real.exp (-r₀ * s))

end

end SigmaModel

