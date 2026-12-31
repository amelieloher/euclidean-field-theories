module

public import SigmaModel.Statements.Spin.Contraction
public import SigmaModel.Statements.Spin.Pairings
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Chart expansions with row coefficients exposed

u.s89.expand (L3472–L3487), u.s89.cov-expansion (L3683–L3698) and
e.spin.same (L3721–L3727). Small chart-polynomial coefficient families carry
the weights used by the connected pairing estimate.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- The literal Taylor coefficient of the linear prediction in its chart scale.
This definition makes cancellation between different starting rows explicit. -/
def spinHarmonicJet {X : Type} [Fintype X] {n l : ℕ} (e : Sph n) (σ : ℝ)
    (p : X → ℝ) (m : ℕ) (z : X × Fin n → ℝ) : Tensor n l :=
  (m.factorial : ℝ)⁻¹ • iteratedDeriv m
    (fun t : ℝ => spinLinear l p (fun x => spinChartReadAmbient e t σ z x)) 0

/-- u.s89.expand, test expansion, L3474–L3485. Inputs: the selector and the graph
chart, the harmonic normalization and Taylor's formula. The coefficient functions
in z do not include a cutoff on the region given here. -/
def SpinHarmonicExpansion.Stmt : Prop :=
  ∀ (n l : ℕ), 3 ≤ n → 1 ≤ l → ∀ K : ℝ, 1 ≤ K →
  ∃ (C b₀ : ℝ) (d : ℕ), 0 < C ∧ 1 < b₀ ∧
  ∀ (b σ : ℝ), b₀ ≤ b → 1 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
  ∀ {X : Type} [Fintype X] (e : Sph n) (p : X → ℝ),
    (∑ x, p x) = 1 → (∑ x, |p x|) ≤ K →
    let G := fun (t : ℝ) (z : X × Fin n → ℝ) =>
      spinLinear (n := n) l p (fun x => spinChartReadAmbient e t σ z x)
    let g := spinNoise b
    let err := fun z => G g z -
      ∑ m ∈ Finset.range 5, g ^ m • spinHarmonicJet (l := l) e σ p m z
    ∀ z, (∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x, j) : Amb n)‖ ≤ σ ^ 18) →
      ‖err z‖ + ‖fderiv ℝ err z‖ ≤ C * g ^ 5 * σ ^ d

/-- u.s89.expand and e.spin.same, L3479–L3486 and L3721–L3727.
After subtracting one row, each Taylor coefficient has an exponentially
summed ordered-monomial representation. The degree is its degree in the
Gaussian inputs, not necessarily its degree in the row entries. -/
def SpinHarmonicJetRows.Stmt : Prop :=
  ∀ (n l m : ℕ), 3 ≤ n → 1 ≤ l → m ≤ 4 →
  ∀ (η K : ℝ), 0 < η → 0 < K → ∃ η' C : ℝ, 0 < η' ∧ 0 < C ∧
  ∀ {X : Type} [Fintype X] (d : X → X → ℝ) (o : X) (e : Sph n) (σ : ℝ), 0 < σ →
    (∀ x, 0 ≤ d o x) →
    ∀ (p p' : X → ℝ), (∑ x, p x) = 1 → (∑ x, p' x) = 1 →
    (∑ x, Real.exp (η * d o x) * |p x|) ≤ K →
    (∑ x, Real.exp (η * d o x) * |p' x|) ≤ K →
    ∀ j : Fin l → Fin n,
      let E := ∑ x, Real.exp (η * d o x) * |p x - p' x|
      ∃ A B : (Fin m → X × Fin n) → ℝ,
        (∀ z, (∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x, j) : Amb n)‖ < σ ^ 20) →
          spinWickEval A z = spinHarmonicJet e σ p m z j ∧
          spinWickEval B z = spinHarmonicJet e σ p' m z j) ∧
        (∑ v, |A v| * Real.exp (η' * ∑ i, d o (v i).1)) ≤ C ∧
        (∑ v, |A v - B v| * Real.exp (η' * ∑ i, d o (v i).1)) ≤ C * E

/-- u.s89.expand, perturbation expansion, L3472–L3477. The inserted coefficient
families are independent of the test rows. The two degrees are the area and
order-one quadratic, and the kinetic, observation and order-one quartics.
Inputs: `SpinAuxPotentialBound`, the compensated polynomials and the graph chart. -/
def SpinActionExpansion.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ), IsBump φ →
  ∀ (A : ℕ → ℝ) (F : FormClass) (c C : ℝ),
  0 < c → 0 < C → ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
  ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
  ∃ (η K b₀ : ℝ) (h : ℕ), 0 < η ∧ 0 < K ∧ 1 < b₀ ∧
  ∀ (b : ℝ), b₀ ≤ b → let r := spinRadius 1 b
  ∀ (D : SpinAuxiliary L r n) (O : StepOps Lattice Lattice),
    SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
    let X := spinAux L r
    let I := (X.Grp 0 × Fin n) ⊕ (X.Grp 1 × Fin n)
    let dist := fun i j : I =>
      let u := Sum.elim Prod.fst (fun y => (X.per 0).proj
        ((ordinaryGrid φ L).mat *ᵥ (X.per 1).lift y.1)) i
      let v := Sum.elim Prod.fst (fun y => (X.per 0).proj
        ((ordinaryGrid φ L).mat *ᵥ (X.per 1).lift y.1)) j
      (X.per 0).dist u v
    ∀ e : Sph n, ∃ (A₂ : (Fin 2 → I) → ℝ) (A₄ : (Fin 4 → I) → ℝ),
      (∀ i, spinWickIncident dist η i A₂ + spinWickIncident dist η i A₄ ≤ K) ∧
      let err := fun q : ((X.Grp 0 × Fin n) → ℝ) × ((X.Grp 1 × Fin n) → ℝ) =>
        let z := Sum.elim q.1 q.2
        D.reducedPotential (ordinaryGrid φ L) e q -
          spinNoise b ^ 2 * (spinWickEval A₂ z + spinWickEval A₄ z)
      ∀ z w, ‖z‖ ≤ D.σ ^ 18 → ‖w‖ ≤ D.σ ^ 12 →
        ‖err (z, w)‖ + ‖fderiv ℝ err (z, w)‖ ≤ K * spinNoise b ^ 4 * D.σ ^ h

end

end SigmaModel

