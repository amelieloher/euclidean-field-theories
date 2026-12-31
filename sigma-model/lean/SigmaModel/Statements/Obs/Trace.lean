module

public import SigmaModel.Defs.Obs.Free

/-!
# Chains of predictions and accumulated variance (paper, L874-L927)

l.obs.trace. The rows and the contraction hold along every sequence of regular grids. The
contraction is printed only inside the proof (L889-L893), but other sections use it
so it is a conclusion here. The variance is stated for the ordinary grid,
because no user has another grid.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- `∑_y w(|y - z|) |f y| ≤ t` for the weight `w(r) = (1 + r)³ e^{cr}` (L880, L888); this includes
absolute convergence. -/
def StarLe (c : ℝ) (z : Lattice) (f : Lattice → ℝ) (t : ℝ) : Prop :=
  ∀ S : Finset Lattice,
    ∑ y ∈ S, (1 + euclNorm (y - z)) ^ 3 * Real.exp (c * euclNorm (y - z)) * |f y| ≤ t

/-- **Rows of chains** (l.obs.trace/rows, L879-L883, proof L886-L894; the corrected statement for the contraction).
First part: one prediction contracts rows with zero sum by `B/ℓ`, and the centre moves to the block.
Second part: the rows of `T_{k,k+m}` are bounded about the ancestor `x_{k+m}`, uniformly in the
number of steps. Inputs: `Prediction`, `IndexSpread`. -/
def TraceRows.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (c B : ℝ) (ℓ₀ : ℕ), 0 < c ∧ 0 < B ∧
    (∀ g : StepGrid, g.IsRegular A → ℓ₀ ≤ g.side →
      ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ), IsForm F κ → g.IsCovariance κ C →
        ∀ (z : Lattice) (f : Lattice → ℝ) (t : ℝ), StarLe c z f t → HasSum f 0 →
          StarLe c (g.index z) (fun Y => ∑' y, f y * g.pred C y Y) (B / g.side * t)) ∧
    ∀ (g : ℕ → StepGrid) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
      (∀ i, (g i).IsRegular A ∧ ℓ₀ ≤ (g i).side ∧ IsForm F (κ i)) → IsFreeTower g κ C →
        ∀ (k m : ℕ) (x : Lattice), StarLe c (ancestor g k x m) (predChain g C k m x) B

/-- **Accumulated variance** (l.obs.trace/variance, L879-L885, proof L895-L926). `m = j - k`
predictions follow level `k`. The first bound is the bulk formula. The second holds at every site of
the torus of side `L^m w` at level `k`, for every side `w ≥ 1` of the last level. The printed
"spatial mean from `k = 0`" is the average over `x` of its case `k = 0`. The input form is any
member of the class, not only a descendant of `Δ`. Inputs: `TraceRows`, `Covariance`,
`Bg.GaussianBlockSquare`, `Bg.LatticeLogSum`, `Bg.TorusFourier`. -/
def TraceVariance.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∀ F : FormClass, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ B : ℝ,
    ∀ (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ), (∀ i, IsForm F (κ i)) →
      IsFreeTower (fun _ => ordinaryGrid φ L) κ C → ∀ k m : ℕ,
        (∀ x, |∑ h ∈ Finset.range m, predVar (fun _ => ordinaryGrid φ L) C k h x -
          m * Real.log L / (2 * Real.pi)| ≤ B) ∧
        ∀ w : ℕ, 0 < w → ∀ x : Site (L ^ m * w) (L ^ m * w),
          |∑ h ∈ Finset.range m, torusPredVar (fun _ => ordinaryGrid φ L) C k h
            (Periods.square (L ^ m * w) (L ^ m * w)) x - m * Real.log L / (2 * Real.pi)| ≤ B

end SigmaModel
