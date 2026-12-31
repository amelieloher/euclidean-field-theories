module

public import KPZ.Defs.Observation.Weak
public import KPZ.Statements.Weak.Dynamic

/-!
# Theorem B of paper 1

`paper-weak/sections/03-results.tex:84-90`, Theorem B (`t.B`), "The flow read from the dynamics".
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **Theorem B of paper 1** (`paper-weak/sections/03-results.tex:84-90`). There is a time
τ ∈ (0, 1], depending only on ρ, with the following properties. The number s(ε, L) exists and lies
between two positive constants, uniformly in ε ≤ 1 ≤ L. For all v > 0 and 0 < ε ≤ R ≤ L with
0 < u_R ≤ u⋆, there is exactly one number Ñ_R > 0 that satisfies (3.6), and
|Q̃_R − u_R| ≤ C u_R², |Ñ_R − 1| ≤ C u_R, |Λ_R − 1| ≤ C u_R. Moreover, the coupling g̃_R satisfies
(1.5) (the flow of Theorem A) in place of g_R. Here u⋆, θ and C are as in Theorem A, possibly
with other values, which depend only on ρ.

Lean form.
* ρ = η ⋆ η: τ, the bounds on s and u⋆, θ, C depend on the mollifier η.
* As in `KPZ.Weak.TheoremA.Stmt`: u_R is the formula (e.u), `KPZ.Weak.runningCoupling η v ε R`,
  and the measurements at radius R are in units of R (`03-results.tex:44`: "At radius R the noise
  then has the smoothing length ε/R, and the torus has the side L/R … the time τ below stands for
  the time τR², and the number s(ε, L) below is used as s(ε/R, L/R)"): those of every stationary
  law μ with cutoff ε/R on the torus of side L/R, every regular white noise ξ on that torus, at
  the time τ, with s(ε/R, L/R).
* s(ε, L) is a function s of (d, l) = (ε, L) with `IsAsymmetryLimit` (the limit of 𝒜/v² as
  v → 0, for every noise), as in `KPZ.Weak.SkewAtOneTime.Stmt`.
* In the flow the measurements at the radii R_k, i ≤ k ≤ j, are those of arbitrary stationary
  laws μ k and noises ξ k at these radii, as in Theorem A, and Ñ_{R_k} is any solution N k of
  (3.6) (it is unique by the first part).
* Added conclusion: g̃_R > 0 (its inverse occurs in the flow). -/
def TheoremB.Stmt : Prop :=
  ∀ η : Mollifier, ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    ∃ (s : ℝ → ℝ≥0∞ → ℝ) (c₁ C₁ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ HasUniformAsymmetryLimit η τ c₁ C₁ s ∧
    ∃ uStar θ C : ℝ, 0 < uStar ∧ uStar < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (v ε R L : ℝ), 0 < v → 0 < ε → ε ≤ R → R ≤ L →
      0 < runningCoupling η v ε R → runningCoupling η v ε R ≤ uStar →
      (∀ μ : Measure Height, IsStationaryLaw η (ε / R) v (ENNReal.ofReal (L / R)) μ →
        ∀ ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ,
          IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
          let u := runningCoupling η v ε R
          (∃! N, IsDynamicRate η (ε / R) v τ μ P ξ N) ∧
          ∀ N : ℝ, IsDynamicRate η (ε / R) v τ μ P ξ N →
            0 < dynamicCoupling η (ε / R) v τ μ P ξ (s (ε / R) (ENNReal.ofReal (L / R))) N ∧
            |dynamicNoise η (ε / R) v τ μ P ξ - u| ≤ C * u ^ 2 ∧
            |N - 1| ≤ C * u ∧
            |dynamicNonlinearity η (ε / R) v τ μ P ξ (s (ε / R) (ENNReal.ofReal (L / R))) - 1| ≤
              C * u) ∧
      ∀ i j : ℕ, i < j →
        let Rk := fun k : ℕ => ε * 2 ^ k
        Rk j ≤ R →
        ∀ μ : ℕ → Measure Height,
          (∀ k ∈ Finset.Icc i j,
            IsStationaryLaw η (ε / Rk k) v (ENNReal.ofReal (L / Rk k)) (μ k)) →
        ∀ ξ : (k : ℕ) → NoiseSpace (ENNReal.ofReal (L / Rk k)) → Ω → ℝ,
          (∀ k ∈ Finset.Icc i j, IsRegularWhiteNoise (ENNReal.ofReal (L / Rk k)) (ξ k) P) →
        ∀ N : ℕ → ℝ, (∀ k ∈ Finset.Icc i j, IsDynamicRate η (ε / Rk k) v τ (μ k) P (ξ k) (N k)) →
          let g := fun k => dynamicCoupling η (ε / Rk k) v τ (μ k) P (ξ k)
            (s (ε / Rk k) (ENNReal.ofReal (L / Rk k))) (N k)
          (∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log 2 / (2 * Real.pi)|) ≤
            C * (g j + (ε / Rk i) ^ θ + (Rk j / L) ^ θ)

end KPZ.Weak
