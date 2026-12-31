module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.FormCalc.Products
public import SigmaModel.Defs.Gradient
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# e.cost.sub, x.s1213.norm, u.s1213.additive

Subdivision of a region and the exterior (paper, L4751–L4757, L4919–L4928, L5633–L5649; also the
second assertion of l.scr.local, L5775–L5800). The proofs are by duality: a smooth test on `Q`
restricts to tests on the cells with the other spins fixed (`Bg.SmoothFormFix`), and the laws of the
cells are conditional laws of the law on `Q` (`Bg.CondTower`, `Bg.CondLawDisintegration`). No
minimiser on a cell is chosen. Measurability in the exterior is `Bg.FibreMeasurable`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace SigmaModel.FormCalc

/-- (e.cost.sub) for a one-form with labels in disjoint cells `E_i ⊆ Q` of any shape, with speeds
`w` on `Q` and `θ_i w` on the cell, `0 ≤ θ_i ≤ 1`, and with a weight `e^{-K}` on spins `P` off the
cells. The minimum over a cell uses the original conditional law, given all other spins. The square
integrability is that of a bounded measurable field in every use. -/
def CostSubWeighted.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n t w : ℕ), 0 < n → ∀ (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) (P : Finset (Site t w)) (K : (Q → Amb n) → ℝ), ContDiff ℝ ∞ K →
    (∀ u v : Q → Amb n, (∀ x : Q, (x : Site t w) ∈ P → u x = v x) → K u = K v) →
    ∀ (I : Type) [Fintype I] (E : I → Finset (Site t w)), (∀ i j, i ≠ j → Disjoint (E i) (E j)) →
    (∀ i, E i ⊆ Q ∧ Disjoint (E i) P) →
    ∀ (sp : Site t w → ℝ) (θ : I → ℝ), (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) →
    ∀ U : Config (Site t w) n → Idx (Site t w) n 1 → 𝕜, Measurable U →
    (∀ q J, (∀ i, (J 0).1 ∉ E i) → U q J = 0) →
    let ν := (condLaw β Q η).withDensity fun q => ENNReal.ofReal (Real.exp (-K (ambient q)))
    MemLp (fun q => arr (boxArr Q U η q)) 2 ν →
    let cost := fun (i : I) (q : Config Q n) =>
      minCost (fun x : E i => θ i * sp x) (boxCls β (E i) U (glue Q q η))
    (∀ i, Integrable (cost i) ν) ∧
      minCost (fun x : Q => sp x) (cls ν (boxArr Q U η)) ≤ ∑ i, ∫ q, cost i q ∂ν

/-- (e.cost.sub) for rotations with a real coefficient and a radius `h_i ≤ h` on each cell. With
coefficients one and `h_i = h_l` this is the printed statement. The cells are not empty: the cost
of a cell is divided by its number of sites. -/
def CostSub.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β h : ℝ), 0 < β → 0 < h → ∀ (Q : Finset (Site t w))
    (η : Config (Site t w) n) (I : Type) [Fintype I] (E : I → Finset (Site t w)),
    (∀ i j, i ≠ j → Disjoint (E i) (E j)) → (∀ i, E i ⊆ Q ∧ (E i).Nonempty) →
    ∀ (r a : I → ℝ), (∀ i, 0 < r i ∧ r i ≤ h) →
    ∀ (f : Site t w → ℝ), (∀ i, ∀ x ∈ E i, f x = a i) → (∀ x, (∀ i, x ∉ E i) → f x = 0) →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
      let cost := fun (i : I) (q : Config Q n) =>
        rotCost (condLaw β (E i) (glue Q q η)) (β / r i ^ 2) A
      (∀ i, Integrable (cost i) (condLaw β Q η)) ∧
        ‖boxPair (𝕜 := ℝ) β h Q (rotArr f fun _ => A) η‖ ^ 2 ≤
          ∑ i, a i ^ 2 * ((E i).card * ∫ q, cost i q ∂condLaw β Q η)

/-- Larger speeds do not increase the cost of `U^w` (L5796–L5800): `v² m_w(U/w) ≤ m_v(U)` if `w ≥
v`. Scale the two-form of the right side by `v²/(w_x w_z)`. With `v = h/√β` the right side is
`ℳ_h(U)`. -/
def SpeedScale.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n : ℕ) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (w : ι → ℝ) (v : ℝ), 0 < v → (∀ x, v ≤ w x) →
    ∀ V V' : FormSp 𝕜 ν 1, IsLabelMul (fun l => (w (l 0))⁻¹) V V' →
      v ^ 2 * minCost w V' ≤ minCost (fun _ => v) V

/-- Weights on the exterior for `NormDual`: bounded measurable `v ≥ 0` which does not depend on the
spins in `Q`, with `‖v‖_{m/(m-1)} ≤ 1`. -/
structure IsExteriorWeight {n t w : ℕ} (μ : Measure (Config (Site t w) n)) (Q : Finset (Site t w))
    (m : ℝ) (v : Config (Site t w) n → ℝ) : Prop where
  measurable : Measurable v
  nonneg : ∀ η, 0 ≤ v η
  bounded : ∃ C, ∀ η, v η ≤ C
  exterior : ∀ η η' : Config (Site t w) n, (∀ x ∉ Q, η x = η' x) → v η = v η'
  norm_le : eLpNorm v (ENNReal.ofReal (m / (m - 1))) μ ≤ 1

/-- x.s1213.norm: the integrand of `𝒩(U)` is a measurable function of the exterior, `𝒩(U)` is at
most the norm of `U` (which may be infinite for a square integrable `U`), and it is the supremum of `E[√v Ψ·U]` over exterior weights `v` and tests `Ψ = KΦ` with `‖Φ‖₂ ≤ 1`
(L4923–L4926; `m = p_-`). `K` is the resolvent of `SlowTests`. The law is any probability law with
the Gibbs property in `Q`, the plane included. The fields are measurable functions of all spins; `Φ`
is represented in this way by `Bg.FibreField`. -/
def NormDual.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n p t w : ℕ), 0 < n → ∀ (β r : ℝ), 0 < β → 0 < r →
    ∀ (Q : Finset (Site t w)) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    μ.bind (Bg.condUpdate β Q) = μ → ∀ m : ℝ, 1 < m →
    ∀ U : Config (Site t w) n → Idx (Site t w) n p → 𝕜, Measurable U →
    let loc := fun (W : Config (Site t w) n → Idx (Site t w) n p → 𝕜) (q : Config (Site t w) n) =>
      arr (boxArr Q W q (Q.restrict q))
    MemLp (loc U) 2 μ →
    Measurable (fun η => ‖(boxPair β r Q U η).fst‖) ∧
    (∀ η η' : Config (Site t w) n, (∀ x ∉ Q, η x = η' x) →
      ‖(boxPair β r Q U η).fst‖ = ‖(boxPair β r Q U η').fst‖) ∧
    slowNorm β r Q (2 * m) U μ ≤ eLpNorm (loc U) (ENNReal.ofReal (2 * m)) μ ∧
    ∀ C : ℝ, 0 ≤ C → (slowNorm β r Q (2 * m) U μ ≤ ENNReal.ofReal C ↔
      ∀ v, IsExteriorWeight μ Q m v → ∀ Φ : Config (Site t w) n → Idx (Site t w) n p → 𝕜,
        Measurable Φ → eLpNorm (loc Φ) 2 μ ≤ 1 →
        ‖∫ η, ((√(v η) : ℝ) : 𝕜) * ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_𝕜 ∂μ‖ ≤ C)

/-- u.s1213.additive (L5633–L5649): the response is superadditive over separated regions. `X` is a
smooth function on the torus whose dependence on the spins in `Q_i` is that of `Y_i`, and `Y_i`
depends on these spins and on those off all regions only. The projections `E_{≠Q}[H] - E_in[H]` of
`H = F - X` are orthogonal. In the proof of t.mob `Y_i = ρ_* X(f)` on the square `Q_i`. -/
def ResponseAdditive.Stmt : Prop :=
  ∀ (n t w : ℕ) [NeZero t] [NeZero w], 0 < n → ∀ (β : ℝ) (I : Type) [Fintype I]
    (Q : I → Finset (Site t w)), (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) →
    (∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j) →
    ∀ (X : LocalFun (Site t w) n) (Y : I → LocalFun (Site t w) n),
    (∀ i, ∀ q q' : Config (Site t w) n, (∀ x ∉ Q i, q x = q' x) →
      X.val q - (Y i).val q = X.val q' - (Y i).val q') →
    (∀ i, ∀ q q' : Config (Site t w) n, (∀ x, (∀ j, j ≠ i → x ∉ Q j) → q x = q' x) →
      (Y i).val q = (Y i).val q') →
    ∀ z : ℝ, 0 < z →
      let M := fun (i : I) (η : Config (Site t w) n) =>
        responseMin (condLaw β (Q i) η) (fun q => (Y i).val (glue (Q i) q η)) z
      (∀ i, Integrable (M i) (torusLaw β t w n)) ∧
        ∑ i, ∫ η, M i η ∂torusLaw β t w n ≤ responseMin (torusLaw β t w n) X.val z

end SigmaModel.FormCalc
