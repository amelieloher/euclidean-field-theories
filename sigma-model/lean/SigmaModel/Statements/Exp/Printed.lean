module

public import SigmaModel.Defs.Exp.Opened
public import SigmaModel.Statements.Exp.Main

/-!
# p.exp.product: the pointwise bound of the marginal density (Paper 1, L1487-L1491)

`DensityTransferBound.Stmt` gives the integrated consequence. Here the density is a statement.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Topology

namespace SigmaModel

open Classical in
/-- p.exp.product (L1487-L1491), "the joint marginal density on `I` has relative derivatives
through order eight bounded there by `C_L (1+M+p+|I|)^C (1+∑_{x∈I}|Y_x|²)^C`".

For a regular step, a window, fixed spins `η`, sites `I₀ ⊆ I` (free, with good windows) and a
rotation of the output in `j ≤ 8` directions of size `u'`, `ρ z` is the density, on the tangent
coordinates, of the law of the spins on `I` at the rotated output `V_z` together with the
coordinates at the sites of `I` outside `I₀`: `w_x ⊥ T_x`, `x ∈ I`, `T` the parent spins of `V`,
and the spin at `x` is the chart spin of `w_x`; at `x ∈ I₀` it is held fixed (there `|w_x| < 1/2`),
elsewhere it turns with its parent (`StepOn.moveInput`), and `w_x` is the tangent coordinate
`ξ_x` of the Gaussian field of the step at `V_z`, turned back by the rotation of the parent. The
tests `Ψ q y` read the spins `q` and the coordinates `y` at the sites outside `I₀`, so the
coordinates are seen also where the chart spin is constant (`|w_x| > 1`). The integrals are over
the ambient fields `v`, with `w = π v` the tangent part and the explicit factor `N v` of the normal
part: a centred Gaussian of variance `g²` at each site, which does not depend on `z`. Hence the
density of `w` is `ρ z w` times a constant (the integral of `N` over the normal lines).

For `z` near `0` the identity holds on all bounded tests of the spins on `I` and the fixed sites
and of the coordinates, which vanish unless `|q_x - T_x| ≤ 3 K_L u` on `I₀` (the support of the
integrand). So it determines `ρ z` almost everywhere there. Each `ρ (·) w` is eight times
differentiable at `0`, and its derivative of order `j` is at most
`K (X_* + |I|)^m (1 + ∑_{x∈I} |Y_x|²)^m ρ 0 w`, with `X_* = 1+M+p`, `Y_x = (w_x - μ_x)/g` and `μ_x`
the mean of the step. The constants `m`, `K` are those of `ForDiskSteps`, so they do not depend on
the region, the window, the sites or the fields. The derivatives are taken at the output `V`; at an
output near `V` apply the statement at that output, if the window hypothesis holds there. -/
def DensityBoundPrinted.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ m K _ _ _ X => ∀ (B : Finset G') (μ : Finset (Mark G G'))
      (η : Config (X.fixed B μ) n) (I₀ I : Finset G) (V : Config G' n),
      I₀ ⊆ I → ∀ hI : I ⊆ X.free B μ,
      (∀ x ∈ I, wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ B ∧
        X.IsGood ⟨B, μ, V, fun y => X.parent V y⟩
          (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x})) →
      ∀ j ≤ 8, ∀ A : Fin j → G' → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      let q₀ := fun (v : I → Amb n) (x : G) =>
        if h : x ∈ I then chartSpin (X.parent V x) (v ⟨x, h⟩) else X.withFixed B μ V η x
      let D : Set (I → Amb n) :=
        {v | ∀ x : I, x.1 ∈ I₀ → ‖tang (X.parent V x : Amb n) (v x)‖ < 1 / 2}
      let π := fun (v : I → Amb n) (x : I) => tang (X.parent V x : Amb n) (v x)
      let N := fun v : I → Amb n =>
        Real.exp (-(1 / 2 : ℝ) * ∑ x : I, (X.eps⁻¹ * inner ℝ (X.parent V x : Amb n) (v x)) ^ 2)
      let ξ := fun (z : Fin j → ℝ) (Z : X.free B μ × Fin n → ℝ)
          (x : {x : I // (x : G) ∉ I₀}) =>
        let V' := rotateSpins A z V
        Matrix.toEuclideanLin (NormedSpace.exp
            (-∑ i, z i • (A i (X.T.blockOf X.g X.T' x.1) : Matrix (Fin n) (Fin n) ℝ)))
          (tangentSample (fun y : X.free B μ => X.parent V' y)
            (fun y => X.mu ⟨B, μ, V', X.withFixed B μ V' η⟩ y) X.eps Z ⟨x.1, hI x.1.2⟩)
      ∃ ρ : (Fin j → ℝ) → (I → Amb n) → ℝ, (∀ z w, 0 ≤ ρ z w) ∧ (∀ z, Measurable (ρ z)) ∧
        (∀ᶠ z in 𝓝 (0 : Fin j → ℝ), IntegrableOn (fun v => ρ z (π v) * N v) D ∧
          ∀ Ψ : Config G n → ({x : I // (x : G) ∉ I₀} → Amb n) → 𝕜,
            Measurable (Function.uncurry Ψ) → (∃ C, ∀ q y, ‖Ψ q y‖ ≤ C) →
            (∀ y, DependsOn (fun q => Ψ q y) ((I ∪ X.fixed B μ : Finset G) : Set G)) →
            (∀ q y, Ψ q y ≠ 0 → ∀ x ∈ I₀,
              X.turnSq (rotateSpins A z V) q x ≤ (3 * X.Kc * X.u) ^ 2) →
            ∫ Z, Ψ (X.sample B μ (rotateSpins A z V) η Z) (ξ z Z) ∂X.noise n B μ =
              ∫ v in D, (ρ z (π v) * N v) •
                Ψ (X.moveInput (I₀ ∪ X.fixed B μ) A z (q₀ v)) (fun x => π v x.1)) ∧
        ∀ v ∈ D, ContDiffAt ℝ 8 (fun z => ρ z (π v)) 0 ∧
          ‖iteratedFDeriv ℝ j (fun z => ρ z (π v)) 0 (fun i => Pi.single i 1)‖ ≤
            K * (X.big + I.card) ^ m *
              (1 + ∑ x : I, ‖X.eps⁻¹ • (π v x -
                X.mu ⟨B, μ, V, X.withFixed B μ V η⟩ x)‖ ^ 2) ^ m * ρ 0 (π v)

end SigmaModel
