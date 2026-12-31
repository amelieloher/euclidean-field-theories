module

public import KPZ.Defs.SHF.Kernels

/-!
# Limit points of the kernels of the mollified equation (SHF paper, limit-point route)

Source:
`paper-shf/sections/02-setting.tex:59-78` (SHF(θ), the reduction to units of
`R_*`), `02-setting.tex:144-174` (Lemma 2.3, the limit of the kernels).

The paper names the limit SHF(θ) of Tsai and uses its uniqueness (T1) and convergence (T2).
Here the flow is any limit point:

* `NoiseSequence`: a sequence of probability spaces with regular white noises of the plane.
* `IsRefLimitAlong η v P Z`: along the strengths `v k`, the plane kernels of the equation in
  units of `R_*` (smoothing length `refCutoff (v k) = e^{-2π/v_k}`) converge in law to `Z`, for
  some sequence of plane noises.
* `IsRefLimitPoint η P Z`: `Z` is a random flow and `IsRefLimitAlong η v P Z` for some
  strengths `v k > 0`, `v k → 0`: a limit point in units of `R_*` (the paper's SHF(θ_*)).
* `IsLimitPoint η θ P Z`: `Z = dilate (R_*(θ)) Z₀` for a reference limit point `Z₀` on the same
  space: a limit point of parameter `θ` (the paper's SHF(θ); θ-limit points are the
  dilations of `θ_*`-limit points).
* `IsLimitAlong η ε v P Z`: the plane kernels with the parameters `(ε k, v k)` converge in law to
  `Z`. For `(ε, v)` in `𝒮(θ)` such limits are θ-limit points (`KPZ.SHF.SeqLimit.Stmt`).
* `SameFddLaw`: equality of finite-dimensional laws of two families.

Since the law of the kernels does not depend on the realisation of the noise, the existential
quantifier over noise sequences could be universal; the existential reading is the weaker
hypothesis, so statements "for every limit point" are the stronger for it.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- A sequence of probability spaces carrying regular white noises of the plane. -/
structure NoiseSequence where
  /-- The sample spaces. -/
  Ω : ℕ → Type
  /-- Their σ-algebras. -/
  m : ∀ k, MeasurableSpace (Ω k)
  /-- The probability measures. -/
  P : ∀ k, Measure (Ω k)
  /-- They are probability measures. -/
  prob : ∀ k, IsProbabilityMeasure (P k)
  /-- The white noises of the plane. -/
  ξ : ∀ k, NoiseSpace ⊤ → Ω k → ℝ
  /-- They are regular white noises. -/
  white : ∀ k, IsRegularWhiteNoise ⊤ (ξ k) (P k)

attribute [instance] NoiseSequence.m NoiseSequence.prob

/-- A sequence of probability spaces carrying regular white noises of the tori of sides
`side k`. -/
structure TorusNoiseSequence (side : ℕ → ℝ≥0∞) where
  /-- The sample spaces. -/
  Ω : ℕ → Type
  /-- Their σ-algebras. -/
  m : ∀ k, MeasurableSpace (Ω k)
  /-- The probability measures. -/
  P : ∀ k, Measure (Ω k)
  /-- They are probability measures. -/
  prob : ∀ k, IsProbabilityMeasure (P k)
  /-- The white noises. -/
  ξ : ∀ k, NoiseSpace (side k) → Ω k → ℝ
  /-- They are regular white noises. -/
  white : ∀ k, IsRegularWhiteNoise (side k) (ξ k) (P k)

attribute [instance] TorusNoiseSequence.m TorusNoiseSequence.prob

/-- Along the cutoffs `ε k` and strengths `v k`, the plane kernels converge in law to `Z`. -/
def IsLimitAlong (η : Mollifier) (ε v : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω) : Prop :=
  ∃ N : NoiseSequence, FlowTendsto N.P (fun k => kernelFlow η (ε k) (v k) (N.ξ k)) P Z

/-- Along the strengths `v k`, the plane kernels of the equation in units of `R_*` converge in
law to `Z`. -/
def IsRefLimitAlong (η : Mollifier) (v : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω) : Prop :=
  IsLimitAlong η (fun k => refCutoff (v k)) v P Z

/-- A limit point in units of `R_*` (the paper's SHF(θ_*)): a random flow that is the limit in
law of the plane kernels along some strengths `v k → 0`. -/
def IsRefLimitPoint (η : Mollifier) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Flow Ω) : Prop :=
  IsRandomFlow Z ∧ ∃ v : ℕ → ℝ, (∀ k, 0 < v k) ∧ Tendsto v atTop (𝓝 0) ∧
    IsRefLimitAlong η v P Z

/-- A limit point of parameter `θ` (the paper's SHF(θ)): the dilation by `R_*(θ)` of a
reference limit point on the same space. -/
def IsLimitPoint (η : Mollifier) (θ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Flow Ω) : Prop :=
  ∃ Z₀ : Flow Ω, IsRefLimitPoint η P Z₀ ∧ Z = dilate (unitLength η θ) Z₀

/-- Two families indexed by `J` with values in `E` have the same finite-dimensional laws. -/
def SameFddLaw {J E : Type*} [MeasurableSpace E] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) (X₁ : J → Ω₁ → E) (P₂ : Measure Ω₂)
    (X₂ : J → Ω₂ → E) : Prop :=
  ∀ (n : ℕ) (j : Fin n → J),
    P₁.map (fun ω (i : Fin n) => X₁ (j i) ω) = P₂.map (fun ω (i : Fin n) => X₂ (j i) ω)

end KPZ.SHF
