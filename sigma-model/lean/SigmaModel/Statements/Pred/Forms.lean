module

public import SigmaModel.Defs.Pred.Matrix

/-!
# l.clk.pred/form
P2:L955–965, L2363–2372, L2384–2408.
Reference perturbation, block energy and sparse cuts.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix ENNReal

namespace SigmaModel

/-- c,B depend on F,h only. C_L is the given reference error constant.
The lower threshold for b may depend on C_L. P2:L2384, L2400–2404. -/
def CutReferenceForm.Stmt : Prop :=
  ∀ (F : FormClass) (h : ℝ), 0 < h → h < F.rate / 4 →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ C_L : ℝ, 0 < C_L → ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ b κ κ₀, b₀ ≤ b → ReferenceBound F h C_L b κ κ₀ →
      PlaneForm c B (h / 2) (convKer κ) ∧
      ∀ p : Fin 2 → ℝ, (∀ j, |p j| ≤ Real.pi) →
        |formSymbol κ p - formSymbol κ₀ p| ≤ B * C_L / b * latticeSymbol p

/-- Weighted rectangular block Poincaré. B depends only on the bump.
The rectangle has both sides L or L+1; the fine support can cross the cut. -/
def CutBlockPoincare.Stmt : Prop :=
  ∀ φ, IsBump φ → ∃ B : ℝ, 0 < B ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
    ∀ g : Grid, g.Legal → L₀ ≤ g.L →
      (∀ f : g.X → ℝ, ∑ x, f x^2 ≤ B * (g.L : ℝ)^2 *
        (dirichlet f + ∑ Y, ((g.Q φ *ᵥ f) Y)^2)) ∧
      (∀ f : Lattice → ℝ, (Function.support f).Finite →
        (∑' x, f x^2) ≤ B * (g.L : ℝ)^2 *
          (planeDirichlet f + ∑' Y, (∑' x, g.liftQ φ Y x * f x)^2))

/-- Sparse defect estimate on every translated square (P2:L2392–2396).
The constant depends only on α; the two strip amplitudes are displayed
explicitly. The rate inequality is enough to discard the y weight. -/
def CutStripSparsity.Stmt : Prop :=
  ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧
    ∀ (g : Grid), g.Legal → ∀ (A D csp rate : ℝ),
      0 ≤ A → 0 ≤ D → 0 < csp → csp ≤ rate →
      ∀ K Kbar : Matrix g.X g.X ℝ, StripBound g.L α A D rate K Kbar →
      ∀ x l, 1 ≤ l → 4 * l ≤ g.fine →
        (∑ z ∈ ball x l, (⨆ y, Real.exp (2 * csp * siteDist z y) *
          |K z y - Kbar z y|^2)) ≤
          C * A^2 * (g.L + D^2) * l / (g.L : ℝ)^2

/-- First part of `CutForms`: the homogeneous reference kernel on every torus. The form constants
of the plane are inherited; `C` depends on the rate only. P2:L2384, L2400–2404. -/
def CutReferenceFold.Stmt : Prop :=
  ∀ rate : ℝ, 0 < rate → ∃ C : ℝ, 0 < C ∧
    ∀ c B : ℝ, 0 < c → 0 < B → ∀ κ : Lattice → ℝ, PlaneForm c B rate (convKer κ) →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      let K := planeFold R (convKer κ)
      K.transpose = K ∧ (∀ x, ∑ y, K x y = 0) ∧
      (∀ x y, |K x y| ≤ C * B * Real.exp (-rate * siteDist x y)) ∧
      ∀ f, c * dirichlet f ≤ quadratic K f ∧ quadratic K f ≤ B * dirichlet f

/-- Second part of `CutForms`: the strip discrepancy is a small form relative to the Dirichlet
form, on the torus and on the plane. `C` depends on the entry rate only. P2:L2392–2404. -/
def CutStripQuadratic.Stmt : Prop :=
  ∀ rate : ℝ, 0 < rate → ∃ C : ℝ, 0 < C ∧
    ∀ α A E : ℝ, 0 < α → 0 ≤ A → 0 ≤ E → ∀ g : Grid, g.Legal →
    ∀ D : Matrix g.X g.X ℝ, D.transpose = D → (∀ x, ∑ y, D x y = 0) →
      StripBound g.L α A E rate D 0 →
      (∀ f, |quadratic D f| ≤ C * A * (1 + E) / g.L * dirichlet f) ∧
      ∀ f : Lattice → ℝ, (Function.support f).Finite →
        |planeQuadratic (shortestLift g.fine D) f| ≤
          C * A * (1 + E) / g.L * planeDirichlet f

/-- c',B' depend on the bump, reference bounds and h, before the strip rates
and amplitudes. The second-moment rate min(h/2,1)/L is fixed before them.
The threshold L₀ may depend on all strip parameters and ε.
Positivity and zero sums are used along the entire segment by applying
this statement to a scaled discrepancy. P2:L2384–2408. -/
def CutForms.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ c B h : ℝ,
    0 < c → 0 < B → 0 < h →
    ∃ c' B' : ℝ, 0 < c' ∧ 0 < B' ∧
    ∀ rate csp α A D ε : ℝ, 0 < csp → 8 * csp < rate → rate < h / 4 →
    0 < α → α < rate / 8 → 0 < A → 0 ≤ D → 0 < ε →
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧
    ∀ g : Grid, g.Legal → L₀ ≤ g.L →
    ∀ (κ : Lattice → ℝ) (K : Matrix g.X g.X ℝ),
      PlaneForm c B (h / 2) (convKer κ) →
      K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      StripBound g.L α A D rate K (planeFold g.fine (convKer κ)) →
      let Kp := liftedK g.fine κ K
      IsQuadratic c' B' csp K ∧
      (∀ f, quadratic K f ≤ B' * dirichlet f) ∧
      SparseDefect ε csp K (planeFold g.fine (convKer κ)) ∧
      PlaneForm (2 * c') B' (2 * csp) Kp ∧
      PlanePrecision g.L c' B' (min (h / 2) 1) (g.liftA φ Kp) ∧
      PlaneForm c' B' (min (h / 2) 1) (convKer κ) ∧
      (∀ f, c' * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤
        quadratic (g.A φ K) f) ∧
      (∀ f, quadratic (g.A φ K) f ≤ B' * ∑ x, f x^2) ∧
      PlanePeriodic g Kp ∧ planeFold g.fine Kp = K ∧
      PlanePeriodic g (g.liftA φ Kp) ∧
      (∀ x, Summable (fun y => |Kp x y|) ∧ (∑' y, |Kp x y|) ≤ B') ∧
      (planeFold g.fine (convKer κ)).transpose = planeFold g.fine (convKer κ) ∧
      (∀ x, ∑ y, planeFold g.fine (convKer κ) x y = 0)

/-- Fourier comparison at the homogeneous end: the reference kernel and the Laplacian commute,
and the symbol of the first is at least `c` times that of the second. P2:L4455–4458. -/
def CutReferenceLaplacian.Stmt : Prop :=
  ∀ c B rate : ℝ, 0 < c → 0 < B → 0 < rate →
    ∀ κ : Lattice → ℝ, PlaneForm c B rate (convKer κ) →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ f : Site R R → ℝ,
      c ^ 2 * ∑ x, ((planeFold R (convKer laplaceForm) *ᵥ f) x) ^ 2 ≤
        ∑ x, ((planeFold R (convKer κ) *ᵥ f) x) ^ 2

end SigmaModel
