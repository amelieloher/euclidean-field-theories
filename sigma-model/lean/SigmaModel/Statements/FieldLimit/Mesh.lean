module

public import SigmaModel.Defs.FieldLimit.Mesh
public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Statements.Bg.Lp.OneStep
public import SigmaModel.Statements.Bg.Paths.GaussCompletion

/-! # l.field.coupling (L8186–L8191, L8205–L8236) -/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff NNReal ENNReal Topology

namespace SigmaModel

/-- l.field.coupling (L8186–L8191), convergence of the discrete compensator.
The smooth tests are stopped separately. The deterministic mesh uses
`IsLangevin` to identify its conditional means and the generator
`Bg.spinDiffusionGen` on smooth tests. Riemann sums converge by continuity
of the paths and the smooth drift on each stopped interval. The continuous
time integral is measurable and finite on a compact window. -/
def FieldMeshTerminal.Stmt : Prop :=
  ∀ (n R d : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β θ T : ℝ),
    0 < β → ∀ (hθ : 0 ≤ θ) (hT : 0 ≤ T),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : IsLangevin β R P q),
    ∀ (V : (Site R R → Amb n) → ℝ) (G : ℝ × (Site R R → Amb n) → Amb d)
      (τ : Fin d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) V → (∀ x, V (ambient x) = torusEnergy β x) →
      ContDiff ℝ (⊤ : ℕ∞) G → (∀ i, τ i ∈ Set.Icc (0 : ℝ) T) →
    let F := fieldMeshFiltration q hq.measurable θ T hθ hT
    let Z := fieldStoppedTest θ τ G q
    let X := fieldMeshCentered P T F Z
    let U := fieldMeshTerminal θ T τ V G q
    AEMeasurable U P ∧
    (∀ m k, @Measurable Ω (Amb d) (F m (k.val + 1)) _ (X m k) ∧ MemLp (X m k) 4 P) ∧
    (∀ m k i, condExp (F m k.val) P (fun o => X m k o i) =ᵐ[P] 0) ∧
    Tendsto (fun m => ∫⁻ o, min 1 (edist (∑ k, X m k o) (U o)) ∂P) atTop (𝓝 0)

/-- l.field.coupling (L8205–L8234), the one-step fourth moments and the
integrated conditional bracket of the same mesh. Apply
`Bg.OneStep.MomentBound` and `Bg.OneStep.CovarianceBound`, with
polarization. Intervals crossing a release are treated by rarity and uniform
bounds. Conditional Fubini applies because the smooth derivatives are bounded
on the compact time–spin domain. -/
def FieldMeshCovariance.Stmt : Prop :=
  ∀ (n R d : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β θ T : ℝ),
    0 < β → ∀ (hθ : 0 ≤ θ) (hT : 0 ≤ T),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : IsLangevin β R P q),
    ∀ (G : ℝ × (Site R R → Amb n) → Amb d) (τ : Fin d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) G → (∀ i, τ i ∈ Set.Icc (0 : ℝ) T) →
    let F := fieldMeshFiltration q hq.measurable θ T hθ hT
    let X := fieldMeshCentered P T F (fieldStoppedTest θ τ G q)
    let Γ := fun (u : ℝ) (o : Ω) => Matrix.of fun (i j : Fin d) =>
      let v := q ((θ * u).toNNReal) o
      2 * θ * ∑ x : Site R R, ∑ a : Fin n,
        fieldGradient (fun w => G (u, w) i) v (fun _ => (x, a)) *
        fieldGradient (fun w => G (u, w) j) v (fun _ => (x, a))
    Tendsto (fun m => ∑ k, ∫⁻ o, ‖X m k o‖ₑ ^ 4 ∂P) atTop (𝓝 0) ∧
    Tendsto (fun m => ∑ k : Fin (m + 1), ∫⁻ o, ENNReal.ofReal (Bg.completionHS
      (Matrix.of (fun i j => condExp (F m k.val) P (fun x => X m k x i * X m k x j) o) -
        Matrix.of (fun i j => condExp (F m k.val) P (fun x =>
          ∫ u in Set.Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)),
            if u ≤ min (τ i) (τ j) then Γ u x i j else 0) o))) ∂P) atTop (𝓝 0)

/-- l.field.coupling (L8186–L8191), approximate a resolvent test in time by
finitely many smooth generator-core tests. Apply Bernstein polynomials to the
continuous graph-valued path, and their first difference formula to the
continuously differentiable value coordinate. Approximate the finitely many
coefficients using `Bg.GeneratorCore.Stmt`. The graph norm controls the
bracket via `FieldStrongBracket.Stmt`. -/
def FieldGraphTimeApprox.Stmt : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Submodule ℝ (E × E)) (T η : ℝ), 0 < T → 0 < η →
    ∀ (f : ℝ → E × E) (v : ℝ → E),
      ContinuousOn f (Set.Icc 0 T) → ContinuousOn v (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, f t ∈ closure (S : Set (E × E))) →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s => (f s).1) (v t) (Set.Icc 0 T) t) →
      ∃ (k : ℕ) (a : Fin k → E × E), (∀ i, a i ∈ S) ∧
        let g := fun t : ℝ => ∑ i : Fin k, t ^ i.val • a i
        ∀ t ∈ Set.Icc 0 T, ‖g t - f t‖ ≤ η ∧ ‖deriv (fun s => (g s).1) t - v t‖ ≤ η

end SigmaModel
