module

public import SigmaModel.Defs.Obs.Tower

/-!
# Differences of two towers of forms (paper, L6773-L6791; Section 7, L2286-L2291)

u.s67.kernel-difference, for both uses: two consecutive levels of the ordinary tower (Section 7),
and an inclined and the ordinary tower after the first step (Section 16). The distance
`InverseFormDiffLe` contracts by `A 0 / ℓ²` in every step, without a loss. Exponential norms are
interpolated from it at each level, always from the rate `F.rate` to `F.rate / 3`; so the rate does
not shrink along the tower. `tower_difference` and `exists_regularTower` in
`Statements/Obs/Assembly.lean` carry out the induction. The part on the maps of edges is the last
clause of `Isometry`.
-/

@[expose] public section

namespace SigmaModel

/-- **One step contracts the difference of the inverse symbols** (L6779-L6783). The common noise
cancels in the alias formula, and `∑ Q² ≤ A 0 / ℓ²`. Uses `OneStepAlias` and the complex Parseval
identity of `Bg.BlockFourier` at a real momentum. -/
def FreeDifferenceContract.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass) (g : StepGrid), g.IsRegular A →
    ∀ (κ κ' : Lattice → ℝ) (C C' : Lattice → Lattice → ℝ) (t : ℝ), 0 ≤ t →
      IsForm F κ → IsForm F κ' → g.IsCovariance κ C → g.IsCovariance κ' C' →
        InverseFormDiffLe κ κ' t →
          InverseFormDiffLe (g.nextForm C) (g.nextForm C') (A 0 / (g.side : ℝ) ^ 2 * t)

/-- **Start and interpolation** (L6779, L6784-L6788). The remainders of fourth order bound the
distance of any two forms of one class. Multiplication by the two symbols gives `|κ - κ'| ≤ C min(t,
e^{-a|x|}) ≤ C √t e^{-a|x|/2}` for the rate `a` of the class; the sums at the rate `a/3` converge.
Uses `Bg.PlaneFourier`. -/
def InverseFormDifference.Stmt : Prop :=
  ∀ F : FormClass, ∃ B : ℝ, 0 < B ∧ ∀ κ κ' : Lattice → ℝ, IsForm F κ → IsForm F κ' →
    InverseFormDiffLe κ κ' B ∧
      ∀ t : ℝ, InverseFormDiffLe κ κ' t → FormDistLe κ κ' F.narrow.rate (B * √t)

/-- **Differences of covariance and prediction** (L6789-L6791) for every side: `𝔡C = -C (𝔡K) C'` and
`𝔡P = (𝔡C) Q*`. Uses `Covariance` and `Bg.KernelProduct`. -/
def CovarianceDifference.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass) (ℓ : ℕ), ∃ Bℓ : ℝ, 0 < Bℓ ∧
    ∀ g : StepGrid, g.IsRegular A → g.side = ℓ →
      ∀ (κ κ' : Lattice → ℝ) (C C' : Lattice → Lattice → ℝ) (t : ℝ),
        IsForm F κ → IsForm F κ' → g.IsCovariance κ C → g.IsCovariance κ' C' →
        FormDistLe κ κ' F.rate t →
          KernelLe (fun x y => euclNorm (x - y)) Bℓ⁻¹ (fun x y => C x y - C' x y)
            (Bℓ * t) (Bℓ * t) ∧
          KernelLe (fun x Y => g.centreDist x Y / g.side) Bℓ⁻¹
            (fun x Y => g.pred C x Y - g.pred C' x Y) (Bℓ * t) (Bℓ * t)

end SigmaModel
