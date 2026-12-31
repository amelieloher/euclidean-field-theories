module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Lemma 10.6: calculus of kernels, and the kernels of the lattice in units of the length

Paper `paper/phi44eps.tex`, lines 3550–3664. Measures on configurations of `m` points are `SignedMeasure (Fin m → Space)` (see `S10/SignedConfigurations.lean`). All norms are in `[0,∞]`; an inequality whose right side is `∞` says
nothing.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-! ### Part (i) -/

/-- **Lemma 10.6 (i)** (`l.fix.calculus`, line 3567), the first two bounds. Paper: "The constants below depend only on the numbers of points … `|∫ dμ| ≤ C‖μ‖`, `‖μ‖ ≤ C‖μ‖₁`". -/
def KernelCalculus.partNorms.Stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ μ : SignedMeasure (Fin m → Space),
    ENNReal.ofReal |μ Set.univ| ≤ ENNReal.ofReal C * configNorm μ ∧ configNorm μ ≤ ENNReal.ofReal C * configNormOne μ.variation

/-- **Lemma 10.6 (i)** (line 3571), the contact. Paper: "`‖𝒞μ‖ ≤ C‖μ‖`."

Form. `𝒞μ` is `signedConfigTrace k μ` with the density `k = spaceHeatKernel 1` (line 3554: "the contact multiplies `μ` by `k(z_{ℓ-1} - z_ℓ)` and forgets these two points"); `m ≥ 1` points remain. -/
def KernelCalculus.partContact.Stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ μ : SignedMeasure (Fin (m + 2) → Space),
    configNorm (signedConfigTrace (spaceHeatKernel 1) μ) ≤ ENNReal.ofReal C * configNorm μ

/-- **Lemma 10.6 (i)** (line 3571), the join. Paper: "`‖𝒥_B(μ,μ')‖ ≤ C‖μ‖‖μ'‖`."

Form. `B` is a set of labels in `{1,…,n}` with `B` and `Bᶜ` not empty (in the paper both have an odd number of elements); `μ` lives on `|B| + 1` points and `μ'` on `|Bᶜ| + 1` points, the last one of each is removed. -/
def KernelCalculus.partJoin.Stmt : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ B : Finset (Fin n), B.Nonempty → Bᶜ.Nonempty → ∀ m m' : ℕ, #B + 1 = m → #Bᶜ + 1 = m' →
    ∀ (μ : SignedMeasure (Fin m → Space)) (μ' : SignedMeasure (Fin m' → Space)),
      configNorm (signedJoin heatLaw B μ μ') ≤ ENNReal.ofReal C * (configNorm μ * configNorm μ')

/-! ### Part (ii) -/

/-- **Lemma 10.6 (ii)** (line 3572). Paper: "Let `μ` be the law of labelled points on a tree whose edges are independent displacements with the signed laws `η₁,…,η_n`. If there are labels on both sides of the first edge, then
`‖μ‖ ≤ C‖η₁‖ ∏_{i ≥ 2} ‖η_i‖₁`."

Form. The tree enters only through the sets `I e` of the labels that the edge `e` separates from a root; the point with the label `i` is the sum of the displacements of the edges with `i ∈ I e` (`treeMeasure`). "Labels on both sides
of the first edge" is `I 0 ≠ ∅` and `I 0 ≠ {1,…,m}`. The statement is for all families of sets, also those that do not come from a tree; the proof is the same. The edges are indexed by `Fin (n+1)`, and `0` is the first one. -/
def KernelCalculus.partTree.Stmt : Prop :=
  ∀ m n : ℕ, ∃ C : ℝ, ∀ I : Fin (n + 1) → Finset (Fin m), (I 0).Nonempty → (I 0)ᶜ.Nonempty → ∀ η : Fin (n + 1) → SignedMeasure Space,
    configNorm (treeMeasure I η) ≤ ENNReal.ofReal C * (displacementNorm (η 0) * ∏ e : Fin n, displacementNormOne (η e.succ).variation)

/-! ### Part (iii) -/

/-- A test function for the evolution: a function of configurations modulo translations in `C¹` that is bounded and has a bounded derivative. For unit tests `q_i` the function `z ↦ ∫ ∏ q_i(a + z_i) da` of e.fix.form is one. -/
structure IsEvolutionTest {m : ℕ} (F : (Fin m → Space) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 F
  bounded : ∃ A : ℝ, ∀ z, |F z| ≤ A ∧ ‖fderiv ℝ F z‖ ≤ A
  translate : ∀ (z : Fin m → Space) (c : Space), F (fun i => z i + c) = F z

/-- **The evolution (e.fix.evolution)** (line 3562) on the lengths `[R₀,R₁]`: `μ̇_R = j(R) ∑_i (μ_R^{(i)} - μ_R) + b_R μ_R + f_R`, "where `μ^{(i)}` is the measure `μ` after an independent displacement of the point `z_i` with the law
`Q_R`", with "`0 ≤ j(R) ≤ 2`, `‖Q_R‖₁ ≤ C` and `b_R ≤ b`"; the bound of `Q_R` is `M`.

The dot is "in the sense of (e.flow.dot)": for every test function `F`
`R ∂_R ∫ F dμ_R = ∫ F dμ̇_R - ∫ ∑_i z_i·∇_i F dμ_R`, and `∑_i z_i·∇_i F(z)` is the derivative of `F` at `z` in the direction `z`. The derivative in `R` is taken within `[R₀,R₁]`.

The last five fields are the regularity that is understood in the paper: `μ_R` and `f_R` have bounded norms `‖·‖₁`, and `j`, `b`, `Q_R` and `f_R` are (weakly) continuous in `R`. For the laws of Section 10 they follow from Proposition 7.1
(`FlowEquation.partSmooth`) and the moments of Proposition 9.1. -/
structure IsKernelEvolution {m : ℕ} (M b R₀ R₁ : ℝ) (j bR : ℝ → ℝ) (Q : ℝ → Measure Space) (μ f : ℝ → SignedMeasure (Fin m → Space)) : Prop where
  jump_nonneg : ∀ R ∈ Set.Icc R₀ R₁, 0 ≤ j R
  jump_le : ∀ R ∈ Set.Icc R₀ R₁, j R ≤ 2
  rate_le : ∀ R ∈ Set.Icc R₀ R₁, bR R ≤ b
  law : ∀ R ∈ Set.Icc R₀ R₁, IsProbabilityMeasure (Q R) ∧ displacementNormOne (Q R) ≤ ENNReal.ofReal M
  equation : ∀ F : (Fin m → Space) → ℝ, IsEvolutionTest F → ∀ R ∈ Set.Icc R₀ R₁,
    HasDerivWithinAt (fun r => ∫ᵛ z, F z ∂•(μ r))
      (R⁻¹ * (j R * ∑ i : Fin m, (∫ᵛ z, ((∫ v, F (z + Pi.single i v) ∂Q R) - F z) ∂•(μ R)) + bR R * (∫ᵛ z, F z ∂•(μ R)) + (∫ᵛ z, F z ∂•(f R)) -
        ∫ᵛ z, fderiv ℝ F z z ∂•(μ R))) (Set.Icc R₀ R₁) R
  norm_bounded : ∃ A : ℝ, ∀ R ∈ Set.Icc R₀ R₁, configNormOne (μ R).variation ≤ ENNReal.ofReal A ∧ configNormOne (f R).variation ≤ ENNReal.ofReal A
  jump_continuous : ContinuousOn j (Set.Icc R₀ R₁)
  rate_continuous : ContinuousOn bR (Set.Icc R₀ R₁)
  law_continuous : ∀ F : Space → ℝ, Continuous F → (∃ A : ℝ, ∀ v, |F v| ≤ A) → ContinuousOn (fun R => ∫ v, F v ∂Q R) (Set.Icc R₀ R₁)
  forcing_continuous : ∀ F : (Fin m → Space) → ℝ, IsEvolutionTest F → ContinuousOn (fun R => ∫ᵛ z, F z ∂•(f R)) (Set.Icc R₀ R₁)

/-- The bound (e.fix.gap, line 3575) at all lengths `R ∈ [R₀,R₁]`:
`‖μ_R‖ ≤ C (R/R₀)^{b-s} ‖μ_{R₀}‖ + C ∫_{R₀}^R (R/r)^{b-s} ‖f_r‖ dr/r`. The integrand is nonnegative, and the integral is in `[0,∞]`. -/
def KernelGapBound {m : ℕ} (C b s R₀ R₁ : ℝ) (μ f : ℝ → SignedMeasure (Fin m → Space)) : Prop :=
  ∀ R ∈ Set.Icc R₀ R₁, configNorm (μ R) ≤ ENNReal.ofReal (C * (R / R₀) ^ (b - s)) * configNorm (μ R₀) +
    ENNReal.ofReal C * ∫⁻ r in Set.Ioc R₀ R, ENNReal.ofReal ((R / r) ^ (b - s) / r) * configNorm (f r)

/-- **Lemma 10.6 (iii)** (line 3573). Paper: "The solution of (e.fix.evolution) satisfies, with `s = 0`, (e.fix.gap). If `μ_{R₀}` and all `f_r` have total mass zero, this holds with `s = 1`. If in addition `ℓ = 2` and their first moments vanish,
it holds with `s = 2`."

Form. "The constants depend only on the numbers of points and on the bound of `Q_R`": `C` is chosen after `m` and `M`. The interval of lengths is `[R₀,R₁]`, with arbitrary `0 < R₀ ≤ R₁`. The first moment of a measure on configurations
of two points is `∫ (z₂ - z₁) dμ`, here coordinate by coordinate. -/
def KernelCalculus.partEvolution.Stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ M : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (b R₀ R₁ : ℝ) (j bR : ℝ → ℝ) (Q : ℝ → Measure Space) (μ f : ℝ → SignedMeasure (Fin m → Space)), 0 < R₀ → R₀ ≤ R₁ →
      IsKernelEvolution M b R₀ R₁ j bR Q μ f →
        KernelGapBound C b 0 R₀ R₁ μ f ∧
        (μ R₀ Set.univ = 0 → (∀ r ∈ Set.Icc R₀ R₁, f r Set.univ = 0) → KernelGapBound C b 1 R₀ R₁ μ f ∧
          ∀ h2 : m = 2, (∀ k : Fin 3, ∫ᵛ z, (z ⟨1, by omega⟩ - z ⟨0, by omega⟩) k ∂•(μ R₀) = 0) →
            (∀ r ∈ Set.Icc R₀ R₁, ∀ k : Fin 3, ∫ᵛ z, (z ⟨1, by omega⟩ - z ⟨0, by omega⟩) k ∂•(f r) = 0) → KernelGapBound C b 2 R₀ R₁ μ f)

/-- **The contraction by a dilation** (e.fix.dilation, line 3622; intermediate statement, the main step of part (iii)). Paper: "the image `μ^u` of `μ` under `z ↦ uz` satisfies `‖μ^u‖ ≤ C u^s ‖μ‖`", for `0 < u ≤ 1`, with `s = 0`; with `s = 1` if
`μ` has total mass zero; with `s = 2` if in addition `ℓ = 2` and the first moment vanishes.

Form. The first moment of a measure on two points has to exist; it does if `‖μ‖₁ < ∞`, which holds for all measures of Section 10 and is assumed for `s = 2`. -/
def KernelDilation.Stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ (μ : SignedMeasure (Fin m → Space)) (u : ℝ), 0 < u → u ≤ 1 →
    let ν : SignedMeasure (Fin m → Space) := μ.map fun z i => u • z i
    configNorm ν ≤ ENNReal.ofReal C * configNorm μ ∧
    (μ Set.univ = 0 → configNorm ν ≤ ENNReal.ofReal (C * u) * configNorm μ ∧
      ∀ h2 : m = 2, configNormOne μ.variation < ⊤ → (∀ k : Fin 3, ∫ᵛ z, (z ⟨1, by omega⟩ - z ⟨0, by omega⟩) k ∂•μ = 0) →
        configNorm ν ≤ ENNReal.ofReal (C * u ^ 2) * configNorm μ)

/-! ### The kernels of the lattice in units of the length -/

/-- The probability measure `K_R` on `ℝ³` that gives the point `x/R` the weight `K_R(x)` (line 1789). -/
def latticeHeatLaw (R : ℝ) : Measure Space := Measure.sum fun x : Site => ENNReal.ofReal (smoothingKernel R x) • Measure.dirac (scaledSite R x)

/-- **The local limit theorem for the heat kernel** (line 3652; a display without a number, "by the local limit theorem"; background, used in the proof of Proposition 10.5 for "the errors of the lattice"). Paper:
"`|k_R(z) - k(z)| ≤ C R⁻² e^{-c|z|}` (`z ∈ R⁻¹ℤ³`), `‖K_R - K‖ ≤ C R⁻²`", where `k_R(z) = R³ K_R(Rz)`.

Form. For `R ≥ 1`. -/
def LatticeHeatKernelLimit.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
    (∀ x : Site, |R ^ 3 * smoothingKernel R x - spaceHeatKernel 1 (scaledSite R x)| ≤ C * R ^ (-2 : ℝ) * Real.exp (-(c * ‖scaledSite R x‖))) ∧
    IsProbabilityMeasure (latticeHeatLaw R) ∧ IsProbabilityMeasure heatLaw ∧
    displacementNorm (signedDiff (latticeHeatLaw R) heatLaw) ≤ ENNReal.ofReal (C * R ^ (-2 : ℝ))

end Phi44Eps
