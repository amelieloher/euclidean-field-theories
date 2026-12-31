module

public import SigmaModel.Defs.Drift.Map
public import SigmaModel.Statements.Obs.Scalar

/-!
# p.drift.map, L2246–2440

The degree-two, degree-four and degree-six maps are the explicit Gaussian
formula `driftFiniteMap` and its plane limit `IsDriftPlaneMap`. The finite
Gaussian is defined by a positive precision. The finite integrands in that
map are polynomials in Gaussian coordinates; Wick supplies integrability.
-/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

/-- p.drift.map, scalar part, L2309–2340. The neighbourhood radius lies
after the input rate h and before the side. The coarse kernel is absolutely summable.
The output strip is independent of h and L. The inverse and prediction use `StepGrid`. -/
def DriftSchurBounds.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let g := ordinaryGrid φ L
          (∀ κ, IsDriftScalar F h ε κ →
            ∃ C, g.IsCovariance κ C ∧ driftAffine (g.nextForm C) = driftAffine κ ∧
              Summable (fun x => |g.nextForm C x| * Real.exp (2 * c * euclNorm x)) ∧
              (∑' x, g.nextForm C x = 0) ∧
              (∀ x, g.nextForm C (quarterTurn x) = g.nextForm C x ∧
                g.nextForm C (swapAxes x) = g.nextForm C x) ∧
              (∀ x y, |C x y| ≤ A * (L : ℝ) ^ 2 * Real.exp (-c * euclNorm (x - y) / L)) ∧
              ∀ x Y, |g.pred C x Y| +
                L * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
                  A * Real.exp (-c * euclNorm (g.index x - Y))) ∧
          ∀ κ κ' C C', IsDriftScalar F h ε κ → IsDriftScalar F h ε κ' →
            g.IsCovariance κ C → g.IsCovariance κ' C' →
            driftStripNorm (g.nextForm C - g.nextForm C') c ≤
              ENNReal.ofReal A * driftStripNorm (κ - κ') h ∧
            (driftAffine κ = driftAffine κ' →
              driftStripNorm (g.nextForm C - g.nextForm C') c ≤
                ENNReal.ofReal (A / (L : ℝ) ^ 2) * driftStripNorm (κ - κ') h)

/-- p.drift.map, L2296–2302 and L2341–2348. Construction of the plane
map on the localized inputs. The precision is positive on the finite
quotients and the folding formulas use absolutely summable entries. -/
def DriftPlaneMap.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass, ∀ (d : ℕ), 2 ≤ d →
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ < F.rate / 4 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ ε : ℝ, 0 < ε ∧
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∀ (κ : Lattice → ℝ) (T : DriftTensors d Lattice) (t : ℝ),
        IsDriftScalar F h ε κ → T.K = convKer κ →
        IsDriftTensor h T.F → IsDriftTensor h T.G →
        IsDriftIsotropic T.F → IsDriftIsotropic T.G →
        ∃ M : DriftTensors d Lattice, IsDriftPlaneMap φ L T t M ∧
          IsDriftTensor c M.F ∧ IsDriftTensor c M.G ∧
          IsDriftIsotropic M.F ∧ IsDriftIsotropic M.G ∧
          (∃ κ', M.K = convKer κ' ∧
            Summable (fun x => |κ' x| * Real.exp (c * euclNorm x)))

/-- u.s67.folding and p.drift.map, L2238–2241 and L2435–2439. A nontrivial
winding requires a cycle. The finite maps are on sides Ls,s, and the
constant is uniform over data in the given tensor norm ball. No decay of `M` is a
hypothesis: the limit `IsDriftPlaneMap` determines `M`, its entries are given by the
absolutely convergent diagrams of the plane, and `c` is chosen below their rate. -/
def DriftMapFolding.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass, ∀ (d : ℕ), 2 ≤ d →
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ < F.rate / 4 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ ε : ℝ, 0 < ε ∧
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∀ B : ℝ, 0 < B → ∃ A : ℝ, 0 < A ∧
      ∀ (κ : Lattice → ℝ) (T M : DriftTensors d Lattice) (t : ℝ), 0 ≤ t → t ≤ 1 →
        IsDriftScalar F h ε κ → T.K = convKer κ →
        IsDriftTensor h T.F → IsDriftTensor h T.G →
        driftTensorNorm (fun x y => euclNorm (x - y)) h T.F ≤ ENNReal.ofReal B →
        driftTensorNorm (fun x y => euclNorm (x - y)) h T.G ≤ ENNReal.ofReal B →
        IsDriftPlaneMap φ L T t M →
        ∀ (s : ℕ) [NeZero s], 3 ≤ s → ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
          let P := Periods.square s s
          driftTensorNorm P.dist c (fun I w =>
            driftSquareMap φ L s T t m I w - (M.fold P).entry m I w) ≤
            ENNReal.ofReal (A * t * Real.exp (-c * s))

/-- The plane trajectory carries the formal congruence for t near zero and
the chart tensors of the unmasked polynomial energies. `κ` comes from the
free recursion, and `a` is the coefficient family of the formal step. The coefficients of `a`
have some exponential decay, so the series of its energy converges (L1065, used by the Ward
identity at L2350–2356), and `κ` has the axis symmetry of the ordinary grid (L2430). -/
def IsDriftMapTrajectory {d : ℕ} (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (κ : ℕ → Lattice → ℝ) (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
    (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ) : Prop :=
  ∀ i,
    IsDriftEnergyJet Finset.univ (κ i) (a i) (T i) ∧
    (T i).K 0 = convKer (κ i) ∧
    driftAffine ((T i).K 0 0) = 1 ∧
    driftAffine ((T i).K 1 0) = 0 ∧ driftAffine ((T i).K 2 0) = 0 ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → IsDriftPlaneMap φ L ((T i).eval t) t (M i t)) ∧
    DriftMapMatches (M i) (T (i + 1)) (α i) (ζ i) ∧
    (∃ (σ : ℕ → ℕ → ℝ) (U : ℝ), CoefBound (a i) σ U) ∧
    ∀ x, κ i (swapAxes x) = κ i x

/-- p.drift.map, L2375–2422. Consecutive differences of the six coefficient
tensors and of the two scalar coefficients decay geometrically. The initial
data are the nearest-neighbour form without polynomial corrections. -/
def DriftMapContraction.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
        (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
        (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
        κ 0 = laplaceForm → a 0 = 0 →
        (∀ i, IsForm F (κ i)) →
        IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ →
        IsDriftMapTrajectory φ L κ a T M α ζ →
        (∀ i, IsDriftJetLocal h (T i)) →
        ∀ i, driftSeriesNorm h (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal C ∧
          driftSeriesNorm h (T (i + 1)) (T i) ≤ ENNReal.ofReal (C * ρ ^ i) ∧
          |α (i + 1) - α i| + |ζ (i + 1) - ζ i| ≤ C * ρ ^ i

/-- p.drift.map, L2424–2440. For a matched trajectory with uniform
coefficient bounds, the finite map has the stated power and winding errors. -/
def DriftMapPeriod.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ < F.rate / 4 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ B : ℝ, 0 < B → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧
    ∀ (κ : ℕ → Lattice → ℝ) (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
      (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
      (∀ i, IsForm F (κ i) ∧ driftSeriesNorm h (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B ∧
        |α i| + |ζ i| ≤ B ∧ IsDriftJetLocal h (T i)) →
      IsDriftMapTrajectory φ L κ a T M α ζ →
      ∀ i (s : ℕ) [NeZero s], 3 ≤ s → ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        let P := Periods.square s s
        let r := driftCoupling (α i) (ζ i) t
        1 / 2 ≤ r ∧ driftTensorNorm P.dist c (fun I w =>
          driftSquareMap φ L s ((T i).eval t) t m I w -
            r * (((T (i + 1)).eval (t / r)).fold P).entry m I w) ≤
          ENNReal.ofReal (C * (t ^ (4 - m / 2) + t * Real.exp (-c * s)))

/-- The part of the coefficient norm indexed by the order in L2375. -/
noncomputable def driftJetPartDistance {d : ℕ} (h : ℝ) (T T' : DriftSeries d Lattice)
    (j : Fin 6) : ℝ≥0∞ :=
  let r := fun x y => euclNorm (y - x)
  ![driftStripNorm (T.K 0 0 - T'.K 0 0) h,
    driftTensorNorm r h (T.F 0 - T'.F 0),
    driftStripNorm (T.K 1 0 - T'.K 1 0) h,
    driftTensorNorm r h (T.G - T'.G),
    driftTensorNorm r h (T.F 1 - T'.F 1),
    driftStripNorm (T.K 2 0 - T'.K 2 0) h] j

/-- p.drift.map, L2410–2422. The six scalar and higher diagonals have
factor at most one quarter on the matched sequence. Higher terms only
charge earlier components of the previous input difference. -/
def DriftMapOneStepBounds.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
      ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
        (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
        (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
        (∀ i, IsForm F (κ i)) →
        IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ →
        IsDriftMapTrajectory φ L κ a T M α ζ →
        (∀ i, IsDriftJetLocal h (T i)) →
        ∀ (i : ℕ) (j : Fin 6),
          let N := fun i k => driftJetPartDistance h (T i) ⟨0, 0, 0⟩ k
          let δ := fun i k => driftJetPartDistance h (T (i + 1)) (T i) k
          (∀ k < j, N i k ≤ ENNReal.ofReal U ∧ N (i + 1) k ≤ ENNReal.ofReal U) →
          N (i + 1) j ≤ ENNReal.ofReal (1 / 4) * N i j + ENNReal.ofReal C ∧
            (N i j ≤ ENNReal.ofReal U →
              δ (i + 1) j ≤ ENNReal.ofReal (1 / 4) * δ i j +
                ENNReal.ofReal C * ∑ k ∈ Finset.univ.filter (· < j), δ i k)

end SigmaModel
