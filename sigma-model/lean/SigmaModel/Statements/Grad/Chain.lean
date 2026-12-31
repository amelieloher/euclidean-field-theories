module

public import SigmaModel.Defs.Grad.Chain
public import SigmaModel.Statements.Grad.Product
public import SigmaModel.Statements.Grad.Velocity
public import SigmaModel.Statements.Stiff.Clock

/-!
# l.grad.weights, p.grad.product on the common compact chain
P2:L2947–2971, L3216–3224, L3467–3492. Convert the actual clock to the finite-sequence
summation interface. The free trace at each step is the ordinary free tower.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff SigmaModel.Pred

namespace SigmaModel

/-- P2:L3482–3486. The bounded single-step increment follows from the
clock and b≥H≥1. The actual reference period is m*L^(J-j). -/
def GradChainClock.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L →
    ∀ C C₁ cρ ρ : ℝ, 0 < C → 0 < C₁ → 0 < cρ → 0 < ρ → ρ < 1 →
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      s.n = n → s.L = L → D.ClockBounds C C₁ cρ ρ →
      GradClockBounds n L s.J s.H B ρ cρ (fun j => D.b (j : ℕ)) (s.sideAt true)

/-- P2:L3467–3474, actual multipliers of the compact chain.
The trace comparison hypothesis is the output of GradReferenceWeights,
with c₀ the spatial mean of the same free prediction variance as in Paper 1. -/
def GradChainProduct.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ C C₁ cρ ρ Ctrace Ecost : ℝ,
      0 < C → 0 < C₁ → 0 < cρ → 0 < ρ → ρ < 1 → 0 < Ctrace → 0 ≤ Ecost →
    ∃ B H₀ : ℝ, 0 < B ∧ 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      s.n = n → s.L = L → H₀ ≤ s.H → D.ClockBounds C C₁ cρ ρ →
    ∀ (κ₀ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ),
      κ₀ 0 = laplaceForm → (∀ j, IsForm F (κ₀ j)) →
      IsFreeTower (fun _ => ordinaryGrid φ L) κ₀ C₀ →
      (∀ i : Fin s.J,
        letI : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
        let c₀ := (∑ x : Site (s.sideAt true 0) (s.sideAt true 0),
          torusPredVar (fun _ => ordinaryGrid φ L) C₀ 0 i.val
            (Periods.square (s.sideAt true 0) (s.sideAt true 0)) x) / (s.sideAt true 0 : ℝ)^2
        0 ≤ chainTrace D φ i ∧ chainTrace D φ i ≤ Ctrace ∧
          |chainTrace D φ i-c₀| ≤ Ctrace/D.b i.val) →
      (∀ i < s.J, 0 < chainMultiplier D φ Ecost i) ∧
      ∀ l i : ℕ, l ≤ i → i ≤ s.J →
        0 < chainProduct D φ Ecost l ∧ 0 < chainProduct D φ Ecost i ∧
        |Real.log (chainProduct D φ Ecost i / chainProduct D φ Ecost l /
          ((L : ℝ)^(2*(i-l)) * (D.b i/D.b l)))| ≤ B*(D.b i)^(-(1/4 : ℝ))

/-- l.grad.weights with the mass inequality of the diagonal correction, for both grids of the
actual chain and with one set of constants. P2:L3216–3224, L3207–3213. -/
def GradChainWeights.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ, IsBump φ → ∀ F : FormClass, ∀ h cK csp α A E : ℝ,
    0 < h → h < F.rate/4 → 0 < csp → 8*csp < cK → cK < h/4 → 0 < α → α < cK/8 →
    0 < A → 0 < E →
  ∃ aW BW : ℝ, 0 < aW ∧ 0 < BW ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L ≥ L₀, ∀ CL C₁ cρ ρ : ℝ, 0 < CL →
  ∃ Ctrace H₀ : ℝ, 0 < Ctrace ∧ 1 ≤ H₀ ∧
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.n = n → s.L = L → H₀ ≤ s.H →
  ∀ (κ₀ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ),
    κ₀ 0 = laplaceForm → (∀ i, IsForm F (κ₀ i)) →
    IsFreeTower (fun _ => ordinaryGrid φ L) κ₀ C₀ →
  ∀ (t : Tests) (η : ℝ) (M : ℕ → ℝ) (M' p : ℝ) (s₀ : ℕ),
    D.LevelBounds t F κ₀ h CL csp η α A E cK M M' p s₀ → D.ClockBounds CL C₁ cρ ρ →
    (∀ ref i, (D.K ref i).transpose = D.K ref i ∧ ∀ x, letI := s.levelNeZero hs ref i
      ∑ y, D.K ref i x y = 0) →
    (∀ ref i, (s.grid hs ref i).Legal) →
    (∀ ref (i : Fin (s.J+1)), letI := s.levelNeZero hs ref i
      (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|chainWeights D φ ref i x y| ≤ BW) ∧
      ∀ x, 3/4 ≤ rowMass (chainWeights D φ ref i) x ∧
        rowMass (chainWeights D φ ref i) x ≤ 5/4) ∧
    (∀ i : Fin s.J,
      letI : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
      let c₀ := (∑ x : Site (s.sideAt true 0) (s.sideAt true 0),
        torusPredVar (fun _ => ordinaryGrid φ L) C₀ 0 i.val
          (Periods.square (s.sideAt true 0) (s.sideAt true 0)) x) / (s.sideAt true 0 : ℝ)^2
      0 ≤ chainTrace D φ i ∧ chainTrace D φ i ≤ Ctrace ∧
        |chainTrace D φ i-c₀| ≤ Ctrace/D.b i.val ∧
        1/2 ≤ lambda s.n (D.b i.val) (chainTrace D φ i)) ∧
    ∀ ref (i : Fin s.J), let g := s.grid hs ref i
      GradWeightTransport g s.n (D.b i.val) (chainTrace D φ i)
        (g.P φ (D.incoming ref i).K) (g.C φ (D.incoming ref i).K)
        (chainWeights D φ ref i.castSucc) (chainWeights D φ ref i.succ)

end SigmaModel
