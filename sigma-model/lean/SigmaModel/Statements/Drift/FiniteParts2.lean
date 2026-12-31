module

public import SigmaModel.Statements.Drift.FiniteParts

/-!
# l.drift.finite, L2238–2244, L2424–2440 and L2463–2484

Scalar winding, matching of the nonconstant action, and stability after pinning.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel

noncomputable section

/-- Coarse scaled action in the fine chart variable v. At w = √r v this
equals the coarse scaled action at t/r in w, including the area terms. -/
def driftFiniteDilatedAction {X : Type} [Fintype X] {d : ℕ}
    (T : DriftTensors d X) (r t : ℝ) (v : X → Amb d) : ℝ :=
  r * driftFiniteEnergyAction T t v + driftFiniteAreaAction t v

/-- One ordered slot of a vertex relative to its coarse anchor. -/
abbrev DriftVertexSlot (d : ℕ) := (Lattice × Fin d) ⊕ (Lattice × Fin d)

/-- The plane offset of a fine or coarse slot, measured in its own lattice units. -/
def driftVertexOffset {d : ℕ} : DriftVertexSlot d → Lattice :=
  Sum.elim Prod.fst Prod.fst

/-- Evaluate one absolutely summable family of anchored vertices on a square pair. -/
def driftVertexSum {d m L s : ℕ} [NeZero L] [NeZero s] (g : StepGrid)
    (b : (Fin m → DriftVertexSlot d) → ℝ)
    (u : Site (L * s) (L * s) → Amb d) (v : Site s s → Amb d) : ℝ :=
  let P := Periods.square (L * s) (L * s)
  let P' := Periods.square s s
  ∑ Y, ∑' J, b J * ∏ i, (J i).elim
    (fun x => u (P.proj ((g.mat *ᵥ P'.lift Y) + x.1)) x.2)
    (fun y => v (Y + P'.proj y.1) y.2)

/-- Paper L1943, L1960–1962, L2231–2241 and L2252–2263.
One anchored vertex representation serves the scalar cumulants, map folding and
its time jets. Fine and coarse slots retain their labels even when sites wrap or
are repeated. `IsDriftTensor` and the entry-norm bound give absolute sums, using
`driftTensorNorm` in the plane. The observation vertices use the finite grid weights.
There is no Gaussian integration in this statement. -/
def DriftVertexFamilies.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ →
    ∀ (h : ℝ), 0 < h → ∀ (L : ℕ) [NeZero L], 8 ≤ L → IsDyadic L →
    ∀ (B : ℝ), 0 < B → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ A : DriftTensors d Lattice,
        IsDriftTensor h A.F → IsDriftTensor h A.G →
        driftTensorNorm (fun x y => euclNorm (y - x)) h A.F ≤ ENNReal.ofReal B →
        driftTensorNorm (fun x y => euclNorm (y - x)) h A.G ≤ ENNReal.ofReal B →
        let bounded := fun (m : ℕ) (b : (Fin m → DriftVertexSlot d) → ℝ) =>
          let w := fun J => |b J| * Real.exp (c * ∑ i, euclNorm (driftVertexOffset (J i)))
          Summable w ∧ (∑' J, w J) ≤ C
        ∃ (b₂ : (Fin 2 → DriftVertexSlot d) → ℝ)
          (b₄ b'₄ : (Fin 4 → DriftVertexSlot d) → ℝ) (b₆ : (Fin 6 → DriftVertexSlot d) → ℝ),
          bounded 2 b₂ ∧ bounded 4 b₄ ∧ bounded 4 b'₄ ∧ bounded 6 b₆ ∧
          ∀ (s : ℕ) [NeZero s], 3 ≤ s →
            let g := ordinaryGrid φ L
            let P := Periods.square (L * s) (L * s)
            let Q := driftAverageMatrix g P (Periods.square s s)
            ∀ u v, driftActionTerms Q (A.fold P) u v =
              (driftVertexSum g b₂ u v + driftVertexSum g b₄ u v,
                driftVertexSum g b'₄ u v + driftVertexSum g b₆ u v)

/-- Time derivatives of the plane map, taken before folding any occurrence. -/
def driftMapTimeJet {d : ℕ} (M : ℝ → DriftTensors d Lattice) (j : ℕ) :
    DriftTensors d Lattice where
  K x y := iteratedDeriv j (fun t => (M t).K x y) 0
  F I w := iteratedDeriv j (fun t => (M t).F I w) 0
  G I w := iteratedDeriv j (fun t => (M t).G I w) 0

/-- At zero coupling the quadratic entry folds exactly. The remaining time
jets are estimated in the unweighted entry norm, which suffices on the pin. -/
def DriftMapJetBound {d : ℕ} (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (T : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice) (E c : ℝ) : Prop :=
  (∀ j ≤ 2, ∀ x, Summable (fun y => |(driftMapTimeJet M j).K x y|)) ∧
  (∀ j ≤ 1, IsDriftTensor c (driftMapTimeJet M j).F) ∧
  IsDriftTensor c (driftMapTimeJet M 0).G ∧
  ∀ (s : ℕ) [NeZero s], 3 ≤ s →
    let P := Periods.square s s
    (∀ I w, driftSquareMap φ L s (T.eval 0) 0 2 I w = ((M 0).fold P).entry 2 I w) ∧
    ∀ m, m = 2 ∨ m = 4 ∨ m = 6 → ∀ j < 4 - m / 2,
      driftTensorNorm P.dist 0 (fun I w =>
        iteratedDeriv j (fun t => driftSquareMap φ L s (T.eval t) t m I w) 0 -
          ((driftMapTimeJet M j).fold P).entry m I w) ≤
        ENNReal.ofReal (E * Real.exp (-c * s))

/-- u.s67.folding, L2238–2241 and L2430–2440. Take time coefficients of the
same weighted Wick sums as in `DriftMapFolding.Stmt`; `DriftVertexFamilies.Stmt`
supplies the anchored inputs and `Covariance.Stmt` the leading inverse.
The relevant time derivatives have absolutely convergent folds. For the
matched path, the fold of its jet is the jet of its fold by finite expansion
in the coefficients of `DriftSeries`.
The exact leading Schur fold is retained for the pinned reference Gaussian. -/
def DriftMapFoldingJets.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < F.rate / 4 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (B : ℝ), 0 < B → ∃ E c : ℝ, 0 < E ∧ 0 < c ∧
      ∀ (κ : Lattice → ℝ) (T : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice),
        IsForm F κ → (∀ x, κ (swapAxes x) = κ x) → T.K 0 = convKer κ →
        IsDriftJetLocal h T → driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B →
        (∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → IsDriftPlaneMap φ L (T.eval t) t (M t)) →
        DriftMapJetBound φ L T M E c

/-- l.drift.finite, L2225–2229 and L2238–2244. The trace of the one- and
two-insertion terms of the fine precision gives area plus winding.
`Covariance.Stmt` supplies the exact absolutely convergent folds.
The first assertion is the one-spin log normalizer by the sphere chart. -/
def DriftFiniteDeterminant.Stmt : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∃ c z₁ z₂, DriftExpansion
    (fun t => Real.log (driftFiniteNormalizer d t)) ((d : ℝ) / 2) c z₁ z₂) ∧
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (B : ℝ), 0 < B →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : Lattice → ℝ) (T : DriftSeries d Lattice),
        IsForm F κ → T.K 0 = convKer κ → IsDriftJetLocal h T →
        driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B →
        ∃ b₁ b₂ : ℝ, ∀ (s : ℕ) [NeZero s], 3 ≤ s →
          let P := Periods.square (L * s) (L * s)
          let Q := driftAverageMatrix (ordinaryGrid φ L) P (Periods.square s s)
          let f := fun t => (d : ℝ) / 2 * Real.log
            (Matrix.of ((T.eval t).fold P).K + Qᵀ * Q).det
          |driftFiniteCoeff 1 f - (s : ℝ) ^ 2 * b₁| +
            |driftFiniteCoeff 2 f - (s : ℝ) ^ 2 * b₂| ≤ C * Real.exp (-c * s)

/-- l.drift.finite, L2238–2244 and L2257–2263. The scalar conditional
cumulants at v = 0 have area limits. The absolute lift sums use the exponential
covariance from `Covariance.Stmt` and the anchored vertices from
`DriftVertexFamilies.Stmt`. The norm bound on T is the uniform input.
Wick ensures Gaussian integrability and cancels disconnected pairs. -/
def DriftFiniteScalarWick.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (B : ℝ), 0 < B →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : Lattice → ℝ) (T : DriftSeries d Lattice),
        IsForm F κ → T.K 0 = convKer κ → IsDriftJetLocal h T →
        driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B →
        ∃ b₁ b₂ : ℝ, ∀ (s : ℕ) [NeZero s], 3 ≤ s →
          let P := Periods.square (L * s) (L * s)
          let Q := driftAverageMatrix (ordinaryGrid φ L) P (Periods.square s s)
          let f := fun t => driftFiniteEffectiveAction Q ((T.eval t).fold P) t 0
          |driftFiniteCoeff 1 f - (s : ℝ) ^ 2 * b₁| +
            |driftFiniteCoeff 2 f - (s : ℝ) ^ 2 * b₂| ≤ C * Real.exp (-c * s)

/-- l.drift.finite, L2238–2244, L2264–2271 and L2424–2440.
Convert `DriftMapJetBound` and `DriftMapMatches` into polynomial coefficient
bounds on the pin. The exact leading fold identifies the reference Hessian.
Absolute lift sums for the matched series follow from `IsDriftJetLocal`.
Wick integrability is as in `DriftFiniteConditional`. -/
def DriftFiniteJetDefects.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (E c : ℝ), 0 < E → 0 < c →
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧
      ∀ (κ : Lattice → ℝ) (T T' : DriftSeries d Lattice)
        (M : ℝ → DriftTensors d Lattice) (α ζ : ℝ),
        IsForm F κ → T.K 0 = convKer κ →
        IsDriftJetLocal h T → IsDriftJetLocal h T' →
        DriftMapJetBound φ L T M E c →
        DriftMapMatches M T' α ζ →
        ∀ (s : ℕ) [NeZero s], 3 ≤ s →
          let P := Periods.square (L * s) (L * s)
          let P' := Periods.square s s
          let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
          let V := fun t => (T.eval t).fold P
          let V' := fun t => (T'.eval t).fold P'
          let r := driftCoupling α ζ
          let A := fun j z => driftFiniteCoeff j (fun t =>
            driftFiniteOutputAction Q (V t) t (driftFiniteUnpin z))
          let D := fun j z => driftFiniteCoeff j (fun t =>
            driftFiniteDilatedAction (V' (t / r t)) (r t) t (driftFiniteUnpin z))
          (1 - Q * (Matrix.of (V 0).K + Qᵀ * Q)⁻¹ * Qᵀ) = Matrix.of (V' 0).K ∧
          ∃ R S : MvPolynomial (DriftFinitePin s d) ℝ,
            R.totalDegree ≤ 6 ∧ S.totalDegree ≤ 6 ∧
            (∀ z, A 1 z = D 1 z + R.eval z ∧ A 2 z = D 2 z + S.eval z) ∧
            driftPolynomialNorm R + driftPolynomialNorm S ≤ C * Real.exp (-c' * s)

/-- l.drift.finite, L2463–2470 and L2476–2483. The pinned reference precision
is positive, its inverse has the diagonal bound, and the first dilated action
coefficient has polynomial growth in coefficient norm. `CoefBound` supplies the
uniform energy coefficients; `pinnedMatrix` is the same minor as in
`DriftFiniteCoarseLaplace`. -/
def DriftFinitePinnedBounds.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (F : FormClass) (σ : ℕ → ℕ → ℝ) (C₀ A₀ h : ℝ), 0 < C₀ → 0 < A₀ → 0 < h →
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∃ q : ℕ,
      ∀ (κ : Lattice → ℝ) (a : PolyCoef) (T : DriftSeries d Lattice) (α ζ : ℝ),
        IsForm F κ → CoefBound a σ C₀ → IsDriftJetLocal h T →
        IsDriftEnergyJet Finset.univ κ a T → |α| + |ζ| ≤ A₀ →
        ∀ (s : ℕ) [NeZero s], 3 ≤ s →
          let V := fun t => (T.eval t).fold (Periods.square s s)
          let H := Bg.pinnedMatrix (Matrix.of (V 0).K) 0
          let r := driftCoupling α ζ
          H.PosDef ∧ (∀ x, H⁻¹ x x ≤ C * (s : ℝ) ^ 4) ∧
          ∃ A : MvPolynomial (DriftFinitePin s d) ℝ,
            A.totalDegree ≤ q ∧ driftPolynomialNorm A ≤ K * (s : ℝ) ^ q ∧
            ∀ z, A.eval z = driftFiniteCoeff 1 (fun t =>
              driftFiniteDilatedAction (V (t / r t)) (r t) t (driftFiniteUnpin z))

/-- l.drift.finite, L2476–2484. Stability of the two integrated log
coefficients, including the Jacobian of v = r⁻¹ᐟ² w.
`DriftPinnedMoments` controls the polynomial defect; Wick also gives
integrability of the baseline coefficients. -/
def DriftFiniteStability.Stmt : Prop :=
  ∀ (d q : ℕ) (C₀ K A₀ E c : ℝ), 0 < C₀ → 0 ≤ K → 0 < A₀ → 0 < E → 0 < c →
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧
    ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ (T : ℝ → DriftTensors d (Site s s)) (α ζ : ℝ), |α| + |ζ| ≤ A₀ →
        (∀ x y, ContDiffAt ℝ 2 (fun t => (T t).K x y) 0) →
        (∀ I w, ContDiffAt ℝ 2 (fun t => (T t).F I w) 0) →
        (∀ I w, ContDiffAt ℝ 2 (fun t => (T t).G I w) 0) →
        (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
          ∀ w, (T t).F I w = A w) →
        (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
          ∀ w, (T t).G I w = A w) →
        let H := Bg.pinnedMatrix (Matrix.of (T 0).K) 0
        H.PosDef → (∀ x, H⁻¹ x x ≤ C₀ * (s : ℝ) ^ 4) →
        let r := driftCoupling α ζ
        let D := fun j z => driftFiniteCoeff j (fun t =>
          driftFiniteDilatedAction (T (t / r t)) (r t) t (driftFiniteUnpin z))
        ∀ (A R S : MvPolynomial (DriftFinitePin s d) ℝ),
          A.totalDegree ≤ q → driftPolynomialNorm A ≤ K * (s : ℝ) ^ q →
          (∀ z, A.eval z = D 1 z) →
          R.totalDegree ≤ 6 → S.totalDegree ≤ 6 →
          driftPolynomialNorm R + driftPolynomialNorm S ≤ E * Real.exp (-c * s) →
          let μ := driftFinitePinnedGaussian d (Matrix.of (T 0).K)
          let B := driftFiniteLogCoeffs μ
            (fun z => D 1 z + R.eval z) (fun z => D 2 z + S.eval z)
          let W := fun j z => driftFiniteCoeff j (fun t =>
            driftFiniteEnergyAction (T t) t (driftFiniteUnpin z) +
            driftFiniteAreaAction t (driftFiniteUnpin z))
          let B' := driftFiniteLogCoeffs μ (W 1) (W 2)
          let l := (d : ℝ) * ((s : ℝ) ^ 2 - 1) / 2
          |B.1 - (B'.1 - l * α)| + |B.2 - (B'.2 - B'.1 * α - l * (ζ - α ^ 2 / 2))| ≤
            C * Real.exp (-c' * s)

end

end SigmaModel
