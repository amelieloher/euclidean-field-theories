module

public import SigmaModel.Defs.Obs.Free

/-!
# The free prediction (paper, L778-L872, L6656-L6697)

p.obs.scalar and the first half of l.count.incline, once for every regular grid. The paper iterates
the alias sum over all levels (e.obs.alias, L820-L837). Here one step maps a class of forms into a
fixed class, and the bounds uniform in the depth follow by induction (`exists_regularTower` in
`Statements/Obs/Assembly.lean`). The one-step form also admits a first inclined step followed by
ordinary ones. Order of the constants: the bounds `A` of the grid (bump), the class `F`, the side.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- `K_0 = Δ` belongs to a class of forms; its symbol is `ω` (L778-L780). -/
def LaplaceForm.Stmt : Prop :=
  (∃ F : FormClass, IsForm F laplaceForm) ∧ ∀ p, formSymbol laplaceForm p = latticeSymbol p

/-- **One step improves the class of forms** (p.obs.scalar/symbol, L785-L789, proof L802-L847;
L6656-L6658, L6690-L6695). There is a class `F'`, depending on the bump only, into which every class
`F` is mapped by one step of large side. Proof on paper: write `1/K = 1/ω + r` with `|r| ≤ C_F` on
the real cube. In `1/K' = 1 + ∑_a |Q̂(k_a)|²/(ℓ² K(k_a))` the remainder contributes at most `C_F ∑
Q² ≤ C_F A/ℓ²` (Parseval on the block). The rest is the case `K = ω` of the proof at L825-L847 and
L6683-L6695. For `ℓ ≥ ℓ₀(F)` the denominators at the nonprincipal aliases have their real lower
bound on a strip which does not depend on `F`. -/
def FreeStep.Stmt : Prop :=
  ∀ A : ℕ → ℝ, ∃ F' : FormClass, ∀ F : FormClass, ∃ ℓ₀ : ℕ, ∀ g : StepGrid, g.IsRegular A →
      ℓ₀ ≤ g.side →
    ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ), IsForm F κ → g.IsCovariance κ C →
        IsForm F' (g.nextForm C)

/-- **The covariance** (p.obs.scalar/covariance, L795, proof L863-L867; L6663-L6670). For each side:
`K + Q*Q` is coercive on the plane; the covariance exists, is unique, decays exponentially, is
symmetric, and has the symmetries of the grid. Uses `Bg.BlockPoincare` for the paths of `IsRegular`,
`Bg.LatticeCombesThomas`. -/
def Covariance.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass) (ℓ : ℕ), ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ g : StepGrid,
      g.IsRegular A → g.side = ℓ →
    ∀ κ : Lattice → ℝ, IsForm F κ →
      (∀ (S : Finset Lattice) (f : Lattice → ℝ), c * ∑ x ∈ S, f x ^ 2 ≤ ∑ x ∈ S, ∑ y ∈ S,
          f x * g.precision κ x y * f y) ∧
      ∃ C : Lattice → Lattice → ℝ, g.IsCovariance κ C ∧ (∀ C', g.IsCovariance κ C' → C' = C) ∧
        KernelLe (fun x y => euclNorm (x - y)) c C B B ∧ (∀ x y, C x y = C y x) ∧
        (∀ x y Z, C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y) ∧ (∀ x y, C (g.turn x)
            (g.turn y) = C x y) ∧
        (g.IsReflective → (∀ x, κ (swapAxes x) = κ x) → (∀ x y, C (swapAxes x)
            (swapAxes y) = C x y) ∧
          ∀ Z, g.nextForm C (swapAxes Z) = g.nextForm C Z)

/-- **The alias formula of one step** (e.obs.alias, L815-L823; L6679). `k_a = ℓ⁻¹ O (p + 2π a)` runs
over the fine momenta above `p`. The printed formula for `i` steps is the `i`-fold iterate; its only
use outside the proof of p.obs.scalar is in l.count.common (L6773), where `FreeStep` replaces it. -/
def OneStepAlias.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass) (g : StepGrid), g.IsRegular A → ∀ (κ : Lattice → ℝ) (C : Lattice →
      Lattice → ℝ),
    IsForm F κ → g.IsCovariance κ C → ∀ D : Finset Lattice, Bg.IsDigitSet g.matᵀ D → ∀ p : Fin 2 →
        ℝ, latticeSymbol p ≠ 0 →
      let k := fun (a : D) μ => (Bg.aliasMomentum g.mat (fun ν => (p ν : ℂ)) a μ).re
      (∀ a, 0 < formSymbol κ (k a)) ∧ (formSymbol (g.nextForm C) p)⁻¹ =
        1 + ∑ a : D, ‖Bg.blockAmplitude g.block (fun x => g.weight x) (fun μ => (k a μ : ℂ))‖ ^ 2 /
          ((g.side : ℝ) ^ 2 * formSymbol κ (k a))

/-- **The prediction** (p.obs.scalar/pred, L795-L798, proof L849-L867; L6670, L6697): up to three
fine differences in any directions, exponential sums over the blocks and over the fine sites,
constants and affine functions are reproduced from the values at the block centres. -/
def Prediction.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (c B : ℝ) (ℓ₀ : ℕ), 0 < c ∧ 0 < B ∧ ∀ g : StepGrid,
      g.IsRegular A → ℓ₀ ≤ g.side →
    ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ), IsForm F κ → g.IsCovariance κ C →
      (∀ ds : List (Fin 2), ds.length ≤ 3 → KernelLe (fun x Y => g.centreDist x Y / g.side) c
        (fun x Y => latticeDiff ds (fun x => g.pred C x Y) x) (B / (g.side : ℝ) ^ ds.length)
          (B * (g.side : ℝ) ^ (2 - (ds.length : ℤ)))) ∧
      (∀ x, HasSum (fun Y => g.pred C x Y) 1) ∧
          (∀ x μ, HasSum (fun Y => g.pred C x Y * g.centre Y μ) (x μ))

/-- The linear relations of one step (L780, L815-L818): `K P = Q* K'`, `K' Q = Q C K`, `Q P = I -
K'`, and `(K + Q*Q) P = Q*`. -/
def NormalEquations.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass) (g : StepGrid), g.IsRegular A → ∀ (κ : Lattice → ℝ) (C : Lattice →
      Lattice → ℝ),
    IsForm F κ → g.IsCovariance κ C →
      kerMul (convKer κ) (g.pred C) = kerMul (kerT g.avg) (convKer (g.nextForm C)) ∧
      kerMul (convKer (g.nextForm C)) g.avg = kerMul (kerMul g.avg C) (convKer κ) ∧
      (∀ Y Z, kerMul g.avg (g.pred C) Y Z = kerOne Y Z - convKer (g.nextForm C) Y Z) ∧
      kerMul (g.precision κ) (g.pred C) = kerT g.avg ∧ g.pred C = kerMul C (kerT g.avg)

end SigmaModel
