module

public import SigmaModel.Defs.Obs.Mirror

/-!
# Edge kernels and the positive decomposition (paper, L790-L794, L868-L872, L929-L1012, L6699-L6747)

`EdgeLift` is the preliminary lift `B̂` of p.obs.scalar. `EdgeMap` is Step 1 of l.obs.isometry,
`Isometry` its conclusion with the corrected lift. All lifts are functions of the form `κ` only.
They are given with bounds for differences, because l.count.common compares three grids
(L6793-L6821) and l.drift.product compares levels. The functions are chosen before the grid and the
level, so the kernels at one level do not depend on the period, the step number or the incoming
strength.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- **The preliminary lift** (p.obs.scalar/edges, L790-L794, proof L869-L872; L6699-L6704,
L6793-L6797). A function `lift` of the form: it is `I` at `Δ`, commutes with the exchange of the
axes, and is Lipschitz in exponential sums at a smaller rate. The average over square symmetries of
L871 and L6701 is part of its construction, so that one function serves both kinds of grid. The curl
term which makes the lift positive has the factor `min(1, dist(κ, Δ)/ε)`: so the lift is `I` at `Δ`,
positive near `Δ` without the curl term, and still Lipschitz and compatible with the exchange. Uses
`Bg.StripDivision`, `Bg.StripCauchy`, `Bg.StripCoefficientDecay`. -/
def EdgeLift.Stmt : Prop :=
  ∀ F : FormClass, ∃ (lift : (Lattice → ℝ) → EdgeCoef) (c B : ℝ), 0 < c ∧ 0 < B ∧ lift laplaceForm =
      edgeScalar 1 ∧
    (∀ κ, IsForm F κ → (lift κ).IsLift κ c B ∧ lift (fun x => κ (swapAxes x)) = (lift κ).swap) ∧
    ∀ (κ κ' : Lattice → ℝ) (t : ℝ), IsForm F κ → IsForm F κ' → FormDistLe κ κ' F.rate t →
        (lift κ).DistLe (lift κ') c (B * t)

/-- **The map of edges** (l.obs.isometry/lift, L952-L955, proof L956-L984; L6705-L6740): `T*∇ = ∇'Q`
and `T B̂' ∇' = B̂ ∇ P` for any two lifts of the input and the output form, with `‖∇ʲ T‖_row ≤ C
ℓ^{-1-j}`, `j = 0, 1`, and `‖T‖_col ≤ C ℓ`. `T` is a function of the grid and of the two lifts, with
a Lipschitz bound whose constant depends on the side (L6799-L6805). It commutes with the
translations and the quarter turn. The exchange of the axes carries the map of `g` to the map of its
mirror image `g.swapGrid` (L6699-L6704, L6936). -/
def EdgeMap.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass) (c B : ℝ), 0 < c → 0 < B →
    ∃ (T : StepGrid → EdgeCoef → EdgeCoef → EdgeOf Lattice → EdgeOf Lattice → ℝ) (c' B' : ℝ)
        (ℓ₀ : ℕ), 0 < c' ∧ 0 < B' ∧
      (∀ g : StepGrid, g.IsRegular A → ℓ₀ ≤ g.side → ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
          (β β' : EdgeCoef),
        IsForm F κ → g.IsCovariance κ C → β.IsLift κ c B → β'.IsLift (g.nextForm C) c B →
          kerMul (kerT (T g β β')) (gradKer unitStep) = kerMul (gradKer unitStep) g.avg ∧
          kerMul (kerMul (T g β β') (edgeKer β')) (gradKer unitStep) =
            kerMul (kerMul (edgeKer β) (gradKer unitStep)) (g.pred C) ∧
          EdgeMapBound g (T g β β') c' B' ∧
          (∀ e f Z, T g β β' (e.1 + g.mat *ᵥ Z, e.2) (f.1 + Z, f.2) = T g β β' e f) ∧
          (∀ e f, T g β β' ((turnEdge e).1 + g.offset, (turnEdge e).2) (turnEdge f) =
            turnSign e.2 * turnSign f.2 * T g β β' e f) ∧
          (∀ e f, T g.swapGrid β.swap β'.swap (swapEdge e) (swapEdge f) = T g β β' e f)) ∧
      ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ Bℓ : ℝ, ∀ g : StepGrid, g.IsRegular A → g.side = ℓ →
          ∀ (κ₁ κ₂ : Lattice → ℝ)
        (C₁ C₂ : Lattice → Lattice → ℝ) (β₁ β₁' β₂ β₂' : EdgeCoef) (t : ℝ), IsForm F κ₁ →
            IsForm F κ₂ → g.IsCovariance κ₁ C₁ →
          g.IsCovariance κ₂ C₂ → β₁.IsLift κ₁ c B → β₂.IsLift κ₂ c B →
              β₁'.IsLift (g.nextForm C₁) c B →
          β₂'.IsLift (g.nextForm C₂) c B → FormDistLe κ₁ κ₂ F.rate t → β₁.DistLe β₂ c t →
              β₁'.DistLe β₂' c t →
            KernelLe (fun e f : EdgeOf Lattice => g.centreDist e.1 f.1 / g.side) c'
              (fun e f => T g β₁ β₁' e f - T g β₂ β₂' e f) (Bℓ * t) (Bℓ * t)

/-- **Positive decomposition** (l.obs.isometry, L932-L947, proof L949-L1012; l.count.incline,
L6742-L6747). There are a common `c₀`, the root `𝖤` as a function of the form, and `𝖬, 𝖭` as
functions of the grid and the form. At depth zero the edge kernel is `I`, so `𝖤_0 = √(1-c₀) I`
(L996, L1096); this is the case `first = true`, `κ = Δ`. The class `F` may be taken as large as one
wishes, so that it contains `Δ` and the outputs of `FreeStep`; `c₀` and the bounds depend on `A, F`,
not on the grid or the level. Last clause: differences at fixed side (L6816-L6821). Uses `EdgeLift`,
`EdgeMap`, `Bg.StripSquareRoot`, `Bg.StripSquareRootDifference`. -/
def Isometry.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (c₀ c B : ℝ) (ℓ₀ : ℕ) (root : (Lattice → ℝ) → EdgeCoef)
      (step : Bool → StepGrid → (Lattice → ℝ) → (Lattice → Lattice → ℝ) → StepOps Lattice Lattice),
    0 < c₀ ∧ c₀ < 1 ∧ 0 < c ∧ 0 < B ∧
    (∀ κ, IsForm F κ → (root κ).IsRoot κ c₀ c B ∧ root (fun x => κ (swapAxes x)) = (root κ).swap) ∧
    (edgeScalar √(1 - c₀)).IsRoot laplaceForm c₀ c B ∧
    (∀ (g : StepGrid) (first : Bool) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ), g.IsRegular A →
        ℓ₀ ≤ g.side → IsForm F κ →
      IsForm F (g.nextForm C) → g.IsCovariance κ C → (first = true → κ = laplaceForm) →
        let O := step first g κ C
        O.IsStep g C (if first then edgeScalar √(1 - c₀) else root κ) (root (g.nextForm C)) ∧
          O.IsExact unitStep unitStep c₀ ∧ O.IsBounded g c B ∧ O.IsCovariant g ∧
          O.SwapPair (step first g.swapGrid (fun x => κ (swapAxes x))
            fun x y => C (swapAxes x) (swapAxes y))) ∧
    (∀ (κ₁ κ₂ : Lattice → ℝ) (t : ℝ), IsForm F κ₁ → IsForm F κ₂ → FormDistLe κ₁ κ₂ F.rate t →
      (root κ₁).DistLe (root κ₂) c (B * t)) ∧
    ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ Bℓ : ℝ, 0 < Bℓ ∧
      ∀ g : StepGrid, g.IsRegular A → g.side = ℓ → ∀ (κ₁ κ₂ : Lattice → ℝ) (C₁ C₂ : Lattice →
          Lattice → ℝ) (t : ℝ), IsForm F κ₁ →
        IsForm F κ₂ → IsForm F (g.nextForm C₁) → IsForm F (g.nextForm C₂) → g.IsCovariance κ₁ C₁ →
            g.IsCovariance κ₂ C₂ →
          FormDistLe κ₁ κ₂ F.rate t → FormDistLe (g.nextForm C₁) (g.nextForm C₂) F.rate t →
          KernelLe (fun (ρ : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) =>
              Sum.elim (fun ρ => g.centreDist (rowSite ρ) (rowSite r))
                  (fun Y => euclNorm (Y - rowSite r)) ρ) Bℓ⁻¹
            (fun ρ r => (step false g κ₁ C₁).isoM ρ r - (step false g κ₂ C₂).isoM ρ r)
                (Bℓ * t) (Bℓ * t) ∧
          KernelLe (fun (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) => euclNorm
              (Sum.elim rowSite id h - rowSite r)) Bℓ⁻¹
            (fun h r => (step false g κ₁ C₁).isoN h r - (step false g κ₂ C₂).isoN h r)
                (Bℓ * t) (Bℓ * t)

/-- **The step on a torus** (l.obs.isometry, last sentence of the proof, L1011; L782, L946): the
folded kernels satisfy the same identities and bounds on every torus whose periods are `𝖶 Γ'`, also
for sides of the blocks torus equal to one or two. The covariance has its own rate `a` and bound
`K`, which depend on the side (`Covariance`). In the fine part of `𝖬` the distance to a block is
measured from its site `𝖶 Y`, which costs the factor `e^c`. Uses `FoldProduct`, `FoldBound`. -/
def TorusStep.Stmt : Prop :=
  ∀ (O : StepOps Lattice Lattice) (g : StepGrid) (c₀ c B a K : ℝ)
      (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G)
    (T' : Periods G'), 0 < c → 0 < a → g.IsLawful → O.avg = g.avg →
        O.IsExact unitStep unitStep c₀ → O.IsBounded g c B → O.IsCovariant g →
      (∃ C ε ε', O.IsStep g C ε ε' ∧ KernelLe (fun x y => euclNorm (x - y)) a C K K ∧
        ∀ x y Z, C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y) → Periods.IsCoarse g T T' →
      let U := O.fold T T'
      U.IsExact T.step T'.step c₀ ∧ KernelLe T.dist a U.cov K K ∧
        KernelLe (fun e f : EdgeOf G => T.dist e.1 f.1) c U.root B B ∧
        KernelLe (fun e f : EdgeOf G' => T'.dist e.1 f.1) c U.root' B B ∧
        KernelLe (fun (ρ : RowOf G) (r : RowOf G') =>
            T.dist (rowSite ρ) (T.siteOf g T' (rowSite r) 0) / g.side) c
          (fun ρ r => U.isoM (Sum.inl ρ) r) (Real.exp c * (B / g.side))
            (Real.exp c * (B * g.side)) ∧
        KernelLe (fun (Y : G') (r : RowOf G') => T'.dist Y (rowSite r)) c
          (fun Y r => U.isoM (Sum.inr Y) r) B B ∧
        KernelLe (fun (h : RowOf G' ⊕ G') (r : RowOf G') =>
          T'.dist (Sum.elim rowSite id h) (rowSite r)) c U.isoN B B

end SigmaModel
