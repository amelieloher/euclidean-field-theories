module

public import SigmaModel.Defs.Obs.Mirror

/-!
# Towers of regular steps and their differences (paper, L778-L801, L932-L947, L6773-L6821)

`RegularTower` collects what holds at all levels of a sequence of regular grids, for one class and
one set of constants. `InverseFormDiffLe` is the distance of two forms which one step contracts; the
exponential norms of the differences are obtained from it at each level afresh, at the fixed rate of
`FormClass.narrow`. `StepOps.DistLe` is the distance of the kernels of two steps with the same grid.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- `|K⁻¹ - K'⁻¹| ≤ t` at all real momenta except zero (L6779). For `t ≥ 0` this is the bound of the
supremum over the punctured cube, because symbols are periodic. -/
def InverseFormDiffLe (κ κ' : Lattice → ℝ) (t : ℝ) : Prop :=
  ∀ p, latticeSymbol p ≠ 0 → |(formSymbol κ p)⁻¹ - (formSymbol κ' p)⁻¹| ≤ t

/-- The same class with one third of the rate. Differences of two forms of `F` are measured, and the
maps of edges constructed, at this rate (L6786-L6788, L6818-L6821). -/
noncomputable def FormClass.narrow (F : FormClass) : FormClass where
  rate := F.rate / 3
  lower := F.lower
  upper := F.upper
  rate_pos := div_pos F.rate_pos (by norm_num)
  lower_pos := F.lower_pos

/-- The kernels `C, P, 𝖬, 𝖭` of two steps with the grid `g` differ by at most `t` in exponential
sums at the rate `a`. -/
structure StepOps.DistLe (O U : StepOps Lattice Lattice) (g : StepGrid) (a t : ℝ) : Prop where
  /-- `C` -/
  cov : KernelLe (fun x y => euclNorm (x - y)) a (fun x y => O.cov x y - U.cov x y) t t
  /-- `P` -/
  pred : KernelLe (fun x Y => g.centreDist x Y / g.side) a (fun x Y => O.pred x Y - U.pred x Y) t t
  /-- `𝖬` -/
  isoM : KernelLe (fun (ρ : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) =>
      Sum.elim (fun ρ => g.centreDist (rowSite ρ) (rowSite r))
        (fun Y => euclNorm (Y - rowSite r)) ρ) a (fun ρ r => O.isoM ρ r - U.isoM ρ r) t t
  /-- `𝖭` -/
  isoN : KernelLe (fun (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) =>
      euclNorm (Sum.elim rowSite id h - rowSite r)) a (fun h r => O.isoN h r - U.isoN h r) t t

/-- The root at level `i`: `√(1-c₀) I` at level zero (L996, L1096), afterwards the given function of
the form. -/
noncomputable def levelRoot (c₀ : ℝ) (root : (Lattice → ℝ) → EdgeCoef) (κ : ℕ → Lattice → ℝ)
    (i : ℕ) : EdgeCoef :=
  if i = 0 then edgeScalar √(1 - c₀) else root (κ i)

/-- **A tower of regular steps** over the grids `g` (p.obs.scalar, l.obs.isometry at all levels):
forms `κ i` and covariances `C i` which start at `Δ`, and the kernels which the functions `root` and
`step` attach to them. The forms lie in `F`, and the steps are regular for `F.narrow`. The fields
`mirror…` say that the mirror images of the grids carry the mirror images of all kernels (L6657,
L6944). -/
structure RegularTower (A : ℕ → ℝ) (F : FormClass) (c₀ c B : ℝ) (root : (Lattice → ℝ) → EdgeCoef)
    (step : Bool → StepGrid → (Lattice → ℝ) → (Lattice → Lattice → ℝ) → StepOps Lattice Lattice)
    (g : ℕ → StepGrid) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) : Prop where
  /-- the first form is `Δ` -/
  start : κ 0 = laplaceForm
  /-- the recursion -/
  tower : IsFreeTower g κ C
  /-- all forms lie in the class -/
  form : ∀ i, IsForm F (κ i)
  /-- the steps are regular -/
  regular : ∀ i, (step (i = 0) (g i) (κ i) (C i)).IsRegularStep (g i) A F.narrow c₀ c B (κ i) (C i)
    (levelRoot c₀ root κ i) (levelRoot c₀ root κ (i + 1))
  /-- the mirror image of the recursion -/
  mirror_tower : IsFreeTower (fun i => (g i).swapGrid) (fun i x => κ i (swapAxes x))
    fun i x y => C i (swapAxes x) (swapAxes y)
  /-- the mirror images of the steps are regular -/
  mirror_regular : ∀ i, (step (i = 0) (g i).swapGrid (fun x => κ i (swapAxes x))
    fun x y => C i (swapAxes x) (swapAxes y)).IsRegularStep (g i).swapGrid A F.narrow c₀ c B
      (fun x => κ i (swapAxes x)) (fun x y => C i (swapAxes x) (swapAxes y))
      (levelRoot c₀ root κ i).swap (levelRoot c₀ root κ (i + 1)).swap
  /-- the maps of the mirror image -/
  mirror_pair : ∀ i, (step (i = 0) (g i) (κ i) (C i)).SwapPair (step (i = 0) (g i).swapGrid
    (fun x => κ i (swapAxes x)) fun x y => C i (swapAxes x) (swapAxes y))
  /-- over reflective grids all kernels are their own mirror images -/
  reflective : (∀ i, (g i).IsReflective) → ∀ i, (∀ x, κ i (swapAxes x) = κ i x) ∧
    (levelRoot c₀ root κ i).swap = levelRoot c₀ root κ i ∧
      (step (i = 0) (g i) (κ i) (C i)).IsSwapCovariant

end SigmaModel
