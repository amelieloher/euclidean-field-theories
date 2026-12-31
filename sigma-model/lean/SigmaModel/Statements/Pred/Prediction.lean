module

public import SigmaModel.Defs.Pred.Matrix

/-!
# l.clk.pred/green
P2:L2373–2378, L2411–2433. Uniform pointwise estimate, then prediction columns.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

/-- The weighted pointwise estimate, uniform over truncation heights.
The constants a,C depend on the bump, precision and reference bounds.
The threshold L₀ may depend on the edge amplitude and edge rate.
The Green estimates and weighted energy estimate enter the proof.
P2:L2411–2431. For g=0 the gradient bound gains 1/L. -/
def CutSupremum.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ c B rate : ℝ, 0 < c → 0 < B → 0 < rate →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ E edgeRate : ℝ, 0 < E → 0 < edgeRate →
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧
    ∀ g : Grid, g.Legal → L₀ ≤ g.L →
    ∀ (κ : Lattice → ℝ) (K : Lattice → Lattice → ℝ) (J : Edge → Edge → ℝ),
      PlaneForm c B rate (convKer κ) →
      PlanePrecision g.L c B rate (g.liftA φ K) →
      DivergenceForm (K - convKer κ) J →
      (∀ e f, |J e f| ≤ E / g.L * Real.exp (-edgeRate * stepNorm (e.1 - f.1))) →
      ∀ (u f : Lattice → ℝ) (v : Edge → ℝ), Solves (g.liftA φ K) u f v →
        ∀ z H a' f₂ fSup v₂ vSup, 0 ≤ H → 0 ≤ a' → a' ≤ a →
          0 ≤ f₂ → 0 ≤ fSup → 0 ≤ v₂ → 0 ≤ vSup →
          let χ := weight g.L a' z H
          WeightedData id χ f f₂ fSup → WeightedData Prod.fst χ v v₂ vSup →
          let M := g.L * f₂ + v₂ + (g.L : ℝ)^2 * fSup + g.L * vSup
          (∀ x, |χ x * u x| ≤ C * M) ∧
          (v = 0 → ∀ e, |χ e.1 * grad u e| ≤ C * M / g.L)

/-- The inverse and sup estimate give prediction columns. Parameters a,B
are the uniform constants in those estimates. Output constants depend only
on those and the bump, before L and remainder. The column has ℓ² data,
including for a repeated periodically cut partition. P2:L2433. -/
def CutPredictionColumns.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ a B : ℝ, 0 < a → 0 < B →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧
    ∀ g : Grid, g.Legal → L₀ ≤ g.L →
    ∀ K G : Lattice → Lattice → ℝ,
      g.IsLiftInverse φ K G →
      (∀ x, HasSum (K x) 0) →
      (∃ N : ℝ, ∀ x, Summable (fun y => |K x y|) ∧ (∑' y, |K x y|) ≤ N) →
      (∀ x y, |G x y| ≤ B * (g.L : ℝ)^2 * Real.exp (-a * stepNorm (x - y) / g.L)) →
      (∀ (u f : Lattice → ℝ), Solves (g.liftA φ K) u f 0 →
        ∀ z H f₂ fSup, 0 ≤ H → 0 ≤ f₂ → 0 ≤ fSup →
          let χ := weight g.L a z H
          WeightedData id χ f f₂ fSup →
          let M := g.L * f₂ + (g.L : ℝ)^2 * fSup
          (∀ x, |χ x * u x| ≤ B * M) ∧
          ∀ e, |χ e.1 * grad u e| ≤ B * M / g.L) →
      PlanePredictionBound g φ G c C ∧
      ∀ x, HasSum (g.liftP φ G x) 1

/-- Periodization of C,P and the coarse Schur kernel. C',P' are the existing
finite definitions. The output constants depend only on the plane rates and
prefactors. The minimal coarse period is three, so no period factor enters.
P2:L2433, L3006, L3228 and L3276–3279. -/
def CutPredictionFold.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ a B : ℝ, 0 < a → 0 < B →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ g : Grid, g.Legal → ∀ K G : Lattice → Lattice → ℝ,
      PlanePeriodic g K → PlanePeriodic g G →
      (∃ aK BK : ℝ, 0 < aK ∧ 0 < BK ∧
        ∀ x y, |K x y| ≤ BK * Real.exp (-aK * stepNorm (x-y))) →
      g.IsLiftInverse φ K G →
      (∀ x y, |G x y| ≤ B * (g.L : ℝ)^2 * Real.exp (-a * stepNorm (x-y) / g.L)) →
      PlanePredictionBound g φ G a B → (∀ x, HasSum (g.liftP φ G x) 1) →
      let K₀ := planeFold g.fine K
      let A := g.A φ K₀
      let T := Periods.square g.fine g.fine
      let T' := Periods.square g.coarse g.coarse
      planeFold g.fine G = g.C φ K₀ ∧
      foldKernel T.lift T'.proj (g.liftP φ G) = g.P φ K₀ ∧
      planeFold g.coarse (LiftSchur g φ G) = GridSchur g φ K₀ ∧
      g.C φ K₀ * A = 1 ∧ A * g.C φ K₀ = 1 ∧
      A * g.P φ K₀ = (g.Q φ).transpose ∧
      g.PredictionBound φ K₀ c C ∧
      (∀ x, ∑ Y, g.P φ K₀ x Y = 1) ∧
      ∀ x y, |g.C φ K₀ x y| ≤ C * (g.L : ℝ)^2 *
        Real.exp (-c * siteDist x y / g.L)

end SigmaModel
