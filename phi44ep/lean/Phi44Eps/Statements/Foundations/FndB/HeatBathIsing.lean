module

public import Phi44Eps.Defs.P1b.HeatBath
public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Phi44Eps.Defs.S9.Chain
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The heat-bath dynamics of a finite Ising model

Background for the appendix (paper `paper/phi44eps.tex`, lines 9344–9474; survey row B26). `X` is finite, the law is `ferroLaw ⊤ b J h` with `b > 0` and a ferromagnetic `J`, and the spins are `± √b`. On the `2^X` configurations the
dynamics is the exponential of a finite matrix, `isingHeatBath b J h t`; `IsingHeatBathMatrix.Stmt` says that it is the semigroup `P_t` of P1b. All bounds are then for finite matrices, at every configuration.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps

section Defs

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- The field `± √b` of a configuration of signs. -/
def spinField (b : ℝ) (σ : X → Bool) : X → ℝ := fun x => if σ x then √b else -√b

/-- The bonds: the matrix `J` with zero on the diagonal (line 9376: "let both vanish on the diagonal"). -/
def bondMatrix (J : Matrix X X ℝ) : Matrix X X ℝ := Matrix.of fun x y => if x = y then 0 else J x y

/-- The conditional probability of `φ(x) = √b` given the other spins. -/
def plusProb (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) (σ : X → Bool) : ℝ := (1 + Real.tanh (√b * ((bondMatrix J *ᵥ spinField b σ) x + h x))) / 2

/-- The generator of the heat-bath dynamics on the configurations: every spin is replaced at rate one by a sample from its conditional law given the other spins (line 9342). -/
def isingRate (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : Matrix (X → Bool) (X → Bool) ℝ := Matrix.of fun σ τ =>
  ∑ x, ((if τ = Function.update σ x true then plusProb b J h x σ else 0) + (if τ = Function.update σ x false then 1 - plusProb b J h x σ else 0) - if τ = σ then 1 else 0)

/-- The transition matrix of the heat-bath dynamics at the time `t`. -/
def isingHeatBath (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (t : ℝ) : Matrix (X → Bool) (X → Bool) ℝ := NormedSpace.exp (t • isingRate b J h)

/-- `(P_t F)(σ)` for a function `F` of the fields. -/
def isingMean (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (t : ℝ) (F : (X → ℝ) → ℝ) (σ : X → Bool) : ℝ := ∑ τ, isingHeatBath b J h t σ τ * F (spinField b τ)

/-- `δF(x)`, the largest change of a function `F` of the configuration under a flip of the spin at `x` (line 9378). -/
def flipChange (F : (X → Bool) → ℝ) (x : X) : ℝ := ⨆ σ : X → Bool, |F (Function.update σ x true) - F (Function.update σ x false)|

end Defs

/-- **The semigroup is a finite matrix** (background; line 9344). The law gives a positive mass to every configuration and none to the other fields; so a class in `L²` is a function of the configuration. The entries of the matrix are
nonnegative with row sums one, and they are continuous in `b`, `J`, `h` and `t` together (line 9405: "depends […] continuously on `b` and on the bonds in `Q`"). -/
def IsingHeatBathMatrix.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X],
    (∀ σ τ : X → Bool, Continuous fun p : ℝ × Matrix X X ℝ × (X → ℝ) × ℝ => isingHeatBath p.1 p.2.1 p.2.2.1 p.2.2.2 σ τ) ∧
    ∀ (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < b → J.IsSymm →
      IsProbabilityMeasure (ferroLaw ⊤ b J h) ∧ (∀ σ, 0 < (ferroLaw ⊤ b J h).real {spinField b σ}) ∧ (∀ᵐ φ ∂ferroLaw ⊤ b J h, ∃ σ, φ = spinField b σ) ∧
      ∀ t : ℝ, 0 ≤ t → (∀ σ τ, 0 ≤ isingHeatBath b J h t σ τ) ∧ (∀ σ, ∑ τ, isingHeatBath b J h t σ τ = 1) ∧
        ∀ F : (X → ℝ) → ℝ, Measurable F → ∃ hF : MemLp F 2 (ferroLaw ⊤ b J h), ∀ σ, heatBathSemigroup (ferroLaw ⊤ b J h) t hF.toLp (spinField b σ) = isingMean b J h t F σ

/-- **Order and flips** (e.heatbath.flip, lines 9376–9383). "So `P_t` preserves increasing functions", and `δ(P_tF) ≤ e^{-t} e^{tbJ} δF` at every site, where `J` vanishes on the diagonal. -/
def IsingHeatBathFlip.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < b → IsFerromagnetic J → ∀ (t : ℝ) (F : (X → ℝ) → ℝ), 0 ≤ t →
    (Monotone F → Monotone (isingMean b J h t F)) ∧
    ∀ x, flipChange (isingMean b J h t F) x ≤ Real.exp (-t) * (NormedSpace.exp ((t * b) • bondMatrix J) *ᵥ flipChange fun σ => F (spinField b σ)) x

/-- **The kernel `I_t`** (e.heatbath.kernel, lines 9383–9393). Paper: "`I_t(x,y) = 𝔼[φ(x)(1-P_t)φ(y)]`" and "`0 ≤ I_t(x,y) ≤ b ∫₀ᵗ e^{sbJ}(x,y) ds`". -/
def IsingHeatBathKernel.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < b → IsFerromagnetic J → ∀ (t : ℝ) (x y : X), 0 ≤ t →
    let I := ∑ σ, (ferroLaw ⊤ b J h).real {spinField b σ} * (spinField b σ x * (spinField b σ y - isingMean b J h t (fun φ => φ y) σ))
    0 ≤ I ∧ I ≤ b * ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y

/-- **The comparison with a box** (lines 9397–9405). Let `Q` be a set of sites and `J'` the bonds inside `Q` only. For `y ∈ Q`, at every configuration,
`|P_t φ(y) - P_t^Q φ(y)| ≤ 2√b ∑_{x∈Q} j_Q(x) ∫₀ᵗ e^{sbJ}(x,y) ds`, with `j_Q(x) = b ∑_{z∉Q} J(x,z)`.

Form. The dynamics with the bonds `J'` lives on all sites; the spins outside `Q` are independent of those in `Q`, so on functions of the spins in `Q` it is the dynamics in `Q`, which is the last clause. -/
def IsingHeatBathBox.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (Q : Finset X), 0 < b → IsFerromagnetic J →
    let J' : Matrix X X ℝ := Matrix.of fun x y => if x ∈ Q ∧ y ∈ Q then J x y else 0
    ∀ (t : ℝ) (y : Q) (σ : X → Bool), 0 ≤ t →
      |isingMean b J h t (fun φ => φ y) σ - isingMean b J' h t (fun φ => φ y) σ| ≤
        2 * √b * ∑ x ∈ Q, (b * ∑ z ∈ Qᶜ, J x z) * ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y ∧
      isingMean b J' h t (fun φ => φ y) σ = isingMean b (J.submatrix ((↑) : Q → X) (↑)) (fun x : Q => h x) t (fun φ => φ y) fun x => σ x

/-- **Weak bonds** (lines 9445–9449). If `b ∑_{y≠x} J(x,y) ≤ 1/2` for every `x`, then "the generator […] has no spectrum between `-1/2` and `0`, and `var(F) ≤ 2 𝓗(F)`", for every field `h`. -/
def IsingWeakBonds.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < b → IsFerromagnetic J → (∀ x, b * ∑ y, bondMatrix J x y ≤ 1 / 2) →
    ∀ F : (X → ℝ) → ℝ, Measurable F → Var[F; ferroLaw ⊤ b J h] ≤ 2 * heatBathForm (ferroLaw ⊤ b J h) F

/-- **The form decreases if we condition on more** (line 9374: "A conditional variance decreases in the mean if we condition on more"). If `μ` is the mixture `∫ κ(k) ν(dk)`, then `∫ 𝓗_{κ(k)}(F) ν(dk) ≤ 𝓗_μ(F)`. In the paper `κ(k)` is
the law `𝔼_{r,k}` and `ν` the law of `h_r`. -/
def HeatBathFormOfMixture.Stmt : Prop :=
  ∀ (X K : Type) [Fintype X] [MeasurableSpace K] (ν : Measure K) (κ : Kernel K (X → ℝ)) (μ : Measure (X → ℝ)), IsProbabilityMeasure ν → IsMarkovKernel κ → μ = ν.bind κ →
    ∀ F : (X → ℝ) → ℝ, Measurable F → MemLp F 2 μ → Integrable (fun k => heatBathForm (κ k) F) ν ∧ ∫ k, heatBathForm (κ k) F ∂ν ≤ heatBathForm μ F

/-- **The spectral measure of the response** (lines 9407–9410). For every law `μ` and every `f ∈ L²(μ)` there is a measure `ϱ` on `[0,∞)` of the mass `𝓗(f)` with `Γ^H_κ = ∫ (κ+x)⁻¹ ϱ(dx)` for all `κ > 0`. For the Ising model
`𝓗(⟨v,φ⟩) ≤ b|v|²`. The limit of such measures ("By Helly's theorem", line 9411) is `StieltjesTransformLimit.Stmt`. -/
def HeatBathSpectrum.Stmt : Prop :=
  (∀ (X : Type) [Fintype X] (μ : Measure (X → ℝ)) [IsProbabilityMeasure μ] (f : (X → ℝ) → ℝ), Measurable f → MemLp f 2 μ →
    ∃ ϱ : Measure ℝ, IsFiniteMeasure ϱ ∧ ϱ (Iio 0) = 0 ∧ ϱ.real univ = heatBathForm μ f ∧ ∀ κ : ℝ, 0 < κ → heatBathResponse μ κ f = ∫ x, (κ + x)⁻¹ ∂ϱ) ∧
  ∀ (X : Type) [Fintype X] [DecidableEq X] (b : ℝ) (J : Matrix X X ℝ) (h v : X → ℝ), 0 < b → J.IsSymm → heatBathForm (ferroLaw ⊤ b J h) (fun φ => v ⬝ᵥ φ) ≤ b * ∑ x, v x ^ 2

/-- **The change of a Gaussian mean along a segment** (lines 9428–9437, in the proof of Lemma A.3(i)). Let `ζ` be a centred Gaussian field with a positive definite covariance `S`, and let `𝔼^w[u] = 𝔼[u(m + w S δ_x + ζ)]`. Then
`(𝔼^{√b}[u] - 𝔼^{-√b}[u])² ≤ 4b e^{bS(x,x)/2} (𝔼^{√b} + 𝔼^{-√b})[(S∂u)(x)²]`. For the smooth functions `u` with compact support; the general case follows by density in the form domain. -/
def GaussianSegment.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (m : X → ℝ) (x : X) (b : ℝ), S.PosDef → 0 < b → ∀ u : SpinTestFunction X,
    let E : ℝ → ((X → ℝ) → ℝ) → ℝ := fun w F => ∫ z, F (m + w • (S *ᵥ Pi.single x 1) + z) ∂centredGaussian S
    let G : (X → ℝ) → ℝ := fun η => (S *ᵥ spinGradient u.1 η) x ^ 2
    (E (√b) u.1 - E (-√b) u.1) ^ 2 ≤ 4 * b * Real.exp (b * S x x / 2) * (E (√b) G + E (-√b) G)

end Phi44Eps
