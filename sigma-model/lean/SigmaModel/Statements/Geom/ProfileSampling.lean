module

public import SigmaModel.Statements.Geom.Profile
public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# b.del.profile, P2:L3982–3990, L4039–4043, L4508–4515

A plane row sum with its second moment compared to the Euclidean metric.
The periodization and the strip discrepancy are treated in the insertion proof.
-/

@[expose] public section

open scoped InnerProductSpace

namespace SigmaModel

/-- Riemann summation of the smooth energy density on the translated unit grid.
The support radius is O(Dt), and the density gradient is O_D(t⁻³). -/
def InsertionProfileRiemann.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ (t : ℝ), 1 ≤ t → ∀ a : E2,
      let q := insertionProfile ψ (D * t) t (ContinuousLinearEquiv.refl ℝ E2)
      let f := fun z : Bg.Lattice =>
        insertionEnergyDensity q (WithLp.toLp 2 (fun i => (z i : ℝ)) - a)
      Summable f ∧ MeasureTheory.Integrable (insertionEnergyDensity q) ∧
        |(∑' z, f z) - insertionEnergy q| ≤ C / t

/-- Taylor expansion of the signed kernel quadratic energy to the sampled
gradient density. Counting both orientations produces the factor 1/4. -/
def InsertionKernelTaylor.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ (D M : ℝ), 1 ≤ D → 0 < M →
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Bg.Lattice → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ p, K (-p) = K p) →
      let v : Bg.Lattice → E2 := fun p => WithLp.toLp 2 (fun i => (p i : ℝ))
      let moment := fun p => |K p| * (1 + ‖v p‖) ^ 3
      Summable moment → (∑' p, moment p) ≤ M →
      (∀ i j : Fin 2,
        |(∑' p : Bg.Lattice, K p * (p i : ℝ) * (p j : ℝ)) +
          (if i = j then 2 else 0)| ≤ ε) →
      ∀ (t : ℝ), 1 ≤ t → ∀ a : E2,
        let q := insertionProfile ψ (D * t) t (ContinuousLinearEquiv.refl ℝ E2)
        let e := fun zp : Bg.Lattice × Bg.Lattice =>
          K zp.2 * ‖q (v (zp.1 + zp.2) - a) - q (v zp.1 - a)‖ ^ 2
        let f := fun z : Bg.Lattice => insertionEnergyDensity q (v z - a)
        Summable (fun zp => |e zp|) ∧ Summable f ∧
        |-(∑' zp, e zp) / 4 - ∑' z, f z| ≤ C * (t⁻¹ + ε)

/-- Taylor and Riemann estimate with signed coefficients, for every translated
centre in the plane and all t≥1. The summability premise includes the third
absolute moment. The double sum is absolute, even for an infinite kernel. -/
def InsertionKernelSampling.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ (D M : ℝ), 1 ≤ D → 0 < M →
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Bg.Lattice → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ p, K (-p) = K p) →
      let v : Bg.Lattice → E2 := fun p => WithLp.toLp 2 (fun i => (p i : ℝ))
      let moment := fun p => |K p| * (1 + ‖v p‖) ^ 3
      Summable moment → (∑' p, moment p) ≤ M →
      (∀ i j : Fin 2,
        |(∑' p : Bg.Lattice, K p * (p i : ℝ) * (p j : ℝ)) +
          (if i = j then 2 else 0)| ≤ ε) →
      ∀ (t : ℝ), 1 ≤ t → ∀ a : E2,
        let q := insertionProfile ψ (D * t) t (ContinuousLinearEquiv.refl ℝ E2)
        let e := fun zp : Bg.Lattice × Bg.Lattice =>
          K zp.2 * ‖q (v (zp.1 + zp.2) - a) - q (v zp.1 - a)‖ ^ 2
        Summable (fun zp => |e zp|) ∧ MeasureTheory.Integrable (insertionEnergyDensity q) ∧
        |-(∑' zp, e zp) / 4 - insertionEnergy q| ≤ C * (t⁻¹ + ε)

end SigmaModel
