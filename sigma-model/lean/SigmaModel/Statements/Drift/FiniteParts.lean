module

public import SigmaModel.Statements.Drift.Finite
public import SigmaModel.Statements.Drift.Map

/-!
# l.drift.finite, L2181–2244, L2248–2300 and L2458–2484

Fixed-side chart and Gaussian coefficient interfaces for the joint integral.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Kronecker

namespace SigmaModel

noncomputable section

/-- Taylor coefficient at zero. -/
def driftFiniteCoeff (j : ℕ) (f : ℝ → ℝ) : ℝ :=
  iteratedDeriv j f 0 / (j.factorial : ℝ)

/-- Scalar quadratic action with the tangent identity understood. -/
def driftFiniteQuadratic {X : Type} [Fintype X] {d : ℕ}
    (K : Matrix X X ℝ) (u : X → Amb d) : ℝ :=
  (∑ x, ∑ y, K x y * inner ℝ (u x) (u y)) / 2

/-- The truncated scaled energy of L2190–2191. -/
def driftFiniteEnergyAction {X : Type} [Fintype X] {d : ℕ}
    (T : DriftTensors d X) (t : ℝ) (u : X → Amb d) : ℝ :=
  driftFiniteQuadratic (Matrix.of T.K) u + t * T.F.diag u / 24 +
    t ^ 2 * T.G.diag u / 720

/-- The two terms of the negative logarithm of graph-chart area, L2296. -/
def driftFiniteAreaAction {X : Type} [Fintype X] {d : ℕ}
    (t : ℝ) (u : X → Amb d) : ℝ :=
  -t * (∑ x, ‖u x‖ ^ 2) / 2 - t ^ 2 * (∑ x, ‖u x‖ ^ 4) / 4

/-- The pinned coordinate index and the insertion of the zero tangent at the pole. -/
abbrev DriftFinitePin (s d : ℕ) := {x : Site s s // x ≠ 0} × Fin d

/-- Read a pinned coordinate field as a full tangent field. -/
def driftFiniteUnpin {s d : ℕ} (z : DriftFinitePin s d → ℝ) : Site s s → Amb d :=
  fun x => if hx : x = 0 then 0 else WithLp.toLp 2 (fun j => z (⟨x, hx⟩, j))

/-- The scalar precision tensored with the tangent identity. -/
def driftFiniteGaussian {X : Type} [Fintype X] [DecidableEq X] (d : ℕ)
    (C : Matrix X X ℝ) : Measure ((X × Fin d) → ℝ) :=
  Bg.gaussianCoords 0 (C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))

/-- The Gaussian on the free sites of the output torus. -/
def driftFinitePinnedGaussian {s : ℕ} [NeZero s] (d : ℕ)
    (K : Matrix (Site s s) (Site s s) ℝ) : Measure (DriftFinitePin s d → ℝ) :=
  driftFiniteGaussian d (Bg.pinnedMatrix K 0)⁻¹

/-- The two log coefficients for an action with first and second coefficients X and Y.
Its uses assert integrability of X, X² and Y via Wick. -/
def driftFiniteLogCoeffs {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (X Y : E → ℝ) : ℝ × ℝ :=
  let m := ∫ x, X x ∂μ
  (-m, -(∫ x, Y x ∂μ) + ((∫ x, X x ^ 2 ∂μ) - m ^ 2) / 2)

/-- The single-spin normalizer from the denominator of `outputDensity` at the pole. -/
def driftFiniteNormalizer (d : ℕ) (t : ℝ) : ℝ :=
  ∫ q : Sph (d + 1),
    Real.exp (-t⁻¹ * ‖(q : Amb (d + 1)) - driftChart (0 : Amb d)‖ ^ 2 / 2)
    ∂sphUnif (d + 1)

/-- The joint action with both area factors before completing the square.
The leading observation discrepancy uses the row sums of Q. -/
def driftFiniteJointAction {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (T : DriftTensors d X) (t : ℝ)
    (u : X → Amb d) (v : Y → Amb d) : ℝ :=
  driftFiniteEnergyAction T t u + (∑ y, ‖v y - ∑ x, Q y x • u x‖ ^ 2) / 2 +
    t * driftChartTerm 4 Q u v + t ^ 2 * driftChartTerm 6 Q u v +
    driftFiniteAreaAction t u + driftFiniteAreaAction t v

/-- The Schur complement and conditional cumulants of L2250–2263.
The scalar at v = 0 is retained here. -/
def driftFiniteEffectiveAction {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {d : ℕ} (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (t : ℝ) (v : Y → Amb d) : ℝ :=
  let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
  let D := driftGaussianTerms Q T C v
  driftFiniteQuadratic (1 - Q * C * Qᵀ) v + t * D.1 + t ^ 2 * D.2

/-- The nonconstant effective action including output area. -/
def driftFiniteOutputAction {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {d : ℕ} (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (t : ℝ) (v : Y → Amb d) : ℝ :=
  driftFiniteEffectiveAction Q T t v - driftFiniteEffectiveAction Q T t 0 +
    driftFiniteAreaAction t v

/-- l.drift.finite, L2204–2212, L2214–2218 and L2472–2475.
Expand the joint integral with one output pinned. The fixed Gaussian reference
is specified by `driftFiniteGaussian` and `driftFinitePinnedGaussian`.
`CoefBound` gives smooth energy and summability, cutoff coercivity gives the
Laplace majorant, and Wick gives integrability of the coefficient polynomials. -/
def DriftFiniteJointLaplace.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (σ : ℕ → ℕ → ℝ) (C₀ : ℝ) (κ : Lattice → ℝ) (a : PolyCoef),
      IsForm F κ → CoefBound a σ C₀ →
    ∀ (T : DriftSeries d Lattice), IsDriftJetLocal h T →
      IsDriftEnergyJet Finset.univ κ a T →
    ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      let P := Periods.square (L * s) (L * s)
      let P' := Periods.square s s
      let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
      let V := fun t => (T.eval t).fold P
      let H := Matrix.of (V 0).K + Qᵀ * Q
      let C := H⁻¹
      let S := 1 - Q * C * Qᵀ
      let μ := driftFinitePinnedGaussian d S
      let ν := driftFiniteGaussian d C
      let W := fun j (z : (DriftFinitePin s d → ℝ) × ((Site (L * s) (L * s) × Fin d) → ℝ)) =>
        let v := driftFiniteUnpin z.1
        let u := fun x => (∑ y, (C * Qᵀ) x y • v y) +
          WithLp.toLp 2 (fun i => z.2 (x, i))
        driftFiniteCoeff j (fun t => driftFiniteJointAction Q (V t) t u v)
      let B := driftFiniteLogCoeffs (μ.prod ν) (W 1) (W 2)
      let U := driftFormalEnergy (n := d + 1) P Finset.univ κ a
      (∀ y, ∑ x, Q y x = 1) ∧
      (∀ t, (Matrix.of (V t).K).IsSymm) ∧
      (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
        ∀ w, (V t).F I w = A w) ∧
      (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
        ∀ w, (V t).G I w = A w) ∧
      (∀ x y, ContDiffAt ℝ 2 (fun t => (V t).K x y) 0) ∧
      (∀ I w, ContDiffAt ℝ 2 (fun t => (V t).F I w) 0) ∧
      (∀ I w, ContDiffAt ℝ 2 (fun t => (V t).G I w) 0) ∧
      H.PosDef ∧ (Bg.pinnedMatrix S 0).PosDef ∧
      Integrable (W 1) (μ.prod ν) ∧ Integrable (fun z => W 1 z ^ 2) (μ.prod ν) ∧
      Integrable (W 2) (μ.prod ν) ∧
      ∀ χ, IsDriftCutoff U χ →
        ∃ c, DriftExpansion (fun t => Real.log (driftPartition U χ t) +
          (s : ℝ) ^ 2 * Real.log (driftFiniteNormalizer d t))
          ((d : ℝ) * (((L * s : ℕ) : ℝ) ^ 2 + (s : ℝ) ^ 2 - 1) / 2) c B.1 B.2

/-- l.drift.finite, L2219–2236 and L2248–2300. Move from the fixed
joint Gaussian to the conditional Wick cumulants of the perturbed precision.
The output area stays in `driftFiniteOutputAction`; the determinant has sign minus
in the log integral. Polynomial integrability uses `Bg.Wick`. This finite
matrix identity is independent of the torus and its cutoffs. -/
def DriftFiniteConditional.Stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (d : ℕ) (o : Y) (Q : Matrix Y X ℝ) (T : ℝ → DriftTensors d X),
    (∀ y, ∑ x, Q y x = 1) →
    (∀ x y, ContDiffAt ℝ 2 (fun t => (T t).K x y) 0) →
    (∀ I w, ContDiffAt ℝ 2 (fun t => (T t).F I w) 0) →
    (∀ I w, ContDiffAt ℝ 2 (fun t => (T t).G I w) 0) →
    (∀ t, (Matrix.of (T t).K).IsSymm) →
    (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, (T t).F I w = A w) →
    (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, (T t).G I w = A w) →
    let H := Matrix.of (T 0).K + Qᵀ * Q
    let C := H⁻¹
    let S := 1 - Q * C * Qᵀ
    H.PosDef → (Bg.pinnedMatrix S o).PosDef →
    let μ := driftFiniteGaussian d (Bg.pinnedMatrix S o)⁻¹
    let ν := driftFiniteGaussian d C
    let v := fun (z : ({y : Y // y ≠ o} × Fin d) → ℝ) (y : Y) =>
      if h : y = o then 0 else WithLp.toLp 2 (fun i => z (⟨y, h⟩, i))
    let W := fun j z =>
      let u := fun x => (∑ y, (C * Qᵀ) x y • v z.1 y) +
        WithLp.toLp 2 (fun i => z.2 (x, i))
      driftFiniteCoeff j (fun t => driftFiniteJointAction Q (T t) t u (v z.1))
    let B := driftFiniteLogCoeffs (μ.prod ν) (W 1) (W 2)
    let A := fun j z => driftFiniteCoeff j (fun t => driftFiniteOutputAction Q (T t) t (v z))
    let B' := driftFiniteLogCoeffs μ (A 1) (A 2)
    let f := fun t => (d : ℝ) / 2 * Real.log (Matrix.of (T t).K + Qᵀ * Q).det
    let g := fun t => driftFiniteEffectiveAction Q (T t) t 0
    B.1 = B'.1 - driftFiniteCoeff 1 f - driftFiniteCoeff 1 g ∧
    B.2 = B'.2 - driftFiniteCoeff 2 f - driftFiniteCoeff 2 g

/-- l.drift.finite, L2188–2193, L2217 and L2458–2467. The coarse
partition coefficients are the pinned Wick integrals of the chart energy
and graph area. Absolute convergence and smoothness follow from `CoefBound`.
`IsDriftEnergyJet` identifies the coefficients and cutoff coercivity controls tails. -/
def DriftFiniteCoarseLaplace.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (F : FormClass) (κ : Lattice → ℝ) (a : PolyCoef)
    (σ : ℕ → ℕ → ℝ) (C₀ : ℝ), IsForm F κ → CoefBound a σ C₀ →
    ∀ (h : ℝ), 0 < h → ∀ (T : DriftSeries d Lattice), IsDriftJetLocal h T →
      IsDriftEnergyJet Finset.univ κ a T →
    ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      let P := Periods.square s s
      let V := fun t => (T.eval t).fold P
      let U := driftFormalEnergy (n := d + 1) P Finset.univ κ a
      let μ := driftFinitePinnedGaussian d (Matrix.of (V 0).K)
      let A := fun j z => driftFiniteCoeff j (fun t =>
        driftFiniteEnergyAction (V t) t (driftFiniteUnpin z) +
        driftFiniteAreaAction t (driftFiniteUnpin z))
      let B := driftFiniteLogCoeffs μ (A 1) (A 2)
      (∀ x y, ContDiffAt ℝ 2 (fun t => (V t).K x y) 0) ∧
      (∀ I w, ContDiffAt ℝ 2 (fun t => (V t).F I w) 0) ∧
      (∀ I w, ContDiffAt ℝ 2 (fun t => (V t).G I w) 0) ∧
      (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
        ∀ w, (V t).F I w = A w) ∧
      (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
        ∀ w, (V t).G I w = A w) ∧
      ∀ χ, IsDriftCutoff U χ → ∃ c,
        DriftExpansion (fun t => Real.log (driftPartition U χ t))
          ((d : ℝ) * ((s : ℝ) ^ 2 - 1) / 2) c B.1 B.2

end

end SigmaModel
