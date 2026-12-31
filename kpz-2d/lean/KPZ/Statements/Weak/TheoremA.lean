module

public import KPZ.Defs.Observation.Weak
public import KPZ.Statements.Sec05.Basic

/-!
# Theorem A of paper 1

`paper-weak/sections/01-introduction.tex:142-155`, Theorem A (`t.A`), "The flow at weak coupling".
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **Theorem A of paper 1** (`paper-weak/sections/01-introduction.tex:142-155`). There are
u⋆, θ ∈ (0, 1) and C < ∞, depending only on ρ, with the following properties for all v > 0 and
0 < ε ≤ R ≤ L such that 0 < u_R ≤ u⋆.
(i) The measurements: |N_R − 1| ≤ C u_R, |V_R − u_R| ≤ C u_R², |Q_R − u_R| ≤ C u_R².
(ii) The coupling: |1/g_R − (1/v − (2π)⁻¹ log(R/ε))| ≤ C.
(iii) The flow: let R_k = 2^k ε. For all 0 ≤ i < j with R_j ≤ R,
∑_{k=i}^{j−1} |1/g_{R_{k+1}} − 1/g_{R_k} + log 2/(2π)| ≤ C (g_{R_j} + (ε/R_i)^θ + (R_j/L)^θ).

Lean form.
* ρ = η ⋆ η: the constants depend on the mollifier η (`∀ η ∃ u⋆ θ C`).
* u_R is the formula (e.u) (`01-introduction.tex:137-140`), `KPZ.Weak.runningCoupling η v ε R`,
  1/u_R = 1/u_ε − (2π)⁻¹ log(R/ε) with u_ε = `cutoffCoupling η v`; the hypothesis 0 < u_R includes
  the positivity of the right side, as the paper says.
* Units: as in the combined paper and its Lean (`KPZ.WeakRadiiBounds`), the measurements at radius R are
  computed in units of R: those of every stationary law μ with cutoff ε/R and torus side L/R
  (`KPZ.IsStationaryLaw η (ε/R) v (L/R) μ`), for every regular white noise on that torus, defined on
  a common probability space (Ω, P). N_R = `KPZ.spread μ`, V_R, Q_R, g_R = Q_R/N_R³ are
  `KPZ.Weak.pointVariance`, `KPZ.Weak.measuredNoise`, `KPZ.Weak.measuredCoupling` (observation at
  the single time R², i.e. 1 in units of R). The paper's physical-unit measurements reduce to these
  by the parabolic scaling of the equation (`01-introduction.tex:13`, "by scaling, R = 1" in the
  proofs of Section 6); that scaling is not formalized here.
* In (iii) the measurements at the radii R_k, i ≤ k ≤ j, are those of arbitrary stationary laws
  μ k and noises ξ k at these radii, as in `KPZ.WeakRadiiBounds`.
* Added conclusion: g_R > 0 (its inverse occurs in (ii) and (iii)). -/
def TheoremA.Stmt : Prop :=
  ∀ η : Mollifier, ∃ uStar θ C : ℝ, 0 < uStar ∧ uStar < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (v ε R L : ℝ), 0 < v → 0 < ε → ε ≤ R → R ≤ L →
      0 < runningCoupling η v ε R → runningCoupling η v ε R ≤ uStar →
      (∀ μ : Measure Height, IsStationaryLaw η (ε / R) v (ENNReal.ofReal (L / R)) μ →
        ∀ ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ,
          IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
          let u := runningCoupling η v ε R
          let g := measuredCoupling η (ε / R) v μ P ξ
          0 < g ∧
          |spread μ - 1| ≤ C * u ∧
          |pointVariance η (ε / R) v μ P ξ - u| ≤ C * u ^ 2 ∧
          |measuredNoise η (ε / R) v μ P ξ - u| ≤ C * u ^ 2 ∧
          |g⁻¹ - (v⁻¹ - (2 * Real.pi)⁻¹ * Real.log (R / ε))| ≤ C) ∧
      ∀ i j : ℕ, i < j →
        let Rk := fun k : ℕ => ε * 2 ^ k
        Rk j ≤ R →
        ∀ μ : ℕ → Measure Height,
          (∀ k ∈ Finset.Icc i j,
            IsStationaryLaw η (ε / Rk k) v (ENNReal.ofReal (L / Rk k)) (μ k)) →
        ∀ ξ : (k : ℕ) → NoiseSpace (ENNReal.ofReal (L / Rk k)) → Ω → ℝ,
          (∀ k ∈ Finset.Icc i j, IsRegularWhiteNoise (ENNReal.ofReal (L / Rk k)) (ξ k) P) →
          let g := fun k => measuredCoupling η (ε / Rk k) v (μ k) P (ξ k)
          (∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log 2 / (2 * Real.pi)|) ≤
            C * (g j + (ε / Rk i) ^ θ + (Rk j / L) ^ θ)

end KPZ.Weak
