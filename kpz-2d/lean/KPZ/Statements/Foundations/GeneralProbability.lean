module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Background statements: general probability

General facts of probability that several proofs of Sections 8 and 9 use and that Mathlib does
not have. Each is a proposition `<Name>.Stmt`; its proof is a theorem of exactly this type.

Conventions. A sub-σ-algebra bound by `∀ 𝓗 : MeasurableSpace Ω` becomes a local instance, so every
statement quantifies the measurability of its random variables before it, and every later
measurability is annotated (`Measurable[𝓗.prod mβ]`, `MeasurableSet[𝓗]`); `Indep`, `iIndep`,
`Integrable` and `condExp` take the ambient σ-algebra from the measure. Conditional expectations
are written `condExp m P f`, never with the notation `P[f | m]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ.Foundations

/-- **Freezing.** Let `Y` be independent of a sub-σ-algebra `𝓗`, with law `ν`. For a function `φ`
of a point of `Ω`, read through `𝓗`, and of a value of `Y`: integrating `φ(·, Y)` over an event of
`𝓗` is integrating `∫ φ(ω, y) dν(y)` over it; and `E[φ(·, Y) | 𝓗](ω) = ∫ φ(ω, y) dν(y)`.

Used in Section 8.5 (Lemma 8.5: "`𝓗_J` independent of the noise on `J`"), in Steps 1 and 3 of
the proof of Lemma 8.5, in the proofs of Lemmas 8.6 and 8.7, in Step 1 of the proofs of
Lemma 9.10 and Proposition 9.17, in Step 1 of the proof of Lemma 9.22 and in the proof of
Lemma 9.23. -/
def Freezing.Stmt : Prop :=
  ∀ (Ω β : Type) [mΩ : MeasurableSpace Ω] [mβ : MeasurableSpace β] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → β), Measurable Y → ∀ ν : Measure β, P.map Y = ν →
  ∀ 𝓗 : MeasurableSpace Ω, 𝓗 ≤ mΩ → Indep 𝓗 (mβ.comap Y) P →
    (∀ φ : Ω × β → ℝ≥0∞, Measurable[𝓗.prod mβ] φ →
      ∀ A : Set Ω, MeasurableSet[𝓗] A →
        ∫⁻ ω in A, φ (ω, Y ω) ∂P = ∫⁻ ω in A, (∫⁻ y, φ (ω, y) ∂ν) ∂P) ∧
    ∀ φ : Ω × β → ℝ, Measurable[𝓗.prod mβ] φ → Integrable (fun ω => φ (ω, Y ω)) P →
      condExp 𝓗 P (fun ω => φ (ω, Y ω)) =ᵐ[P] fun ω => ∫ y, φ (ω, y) ∂ν

/-- **Independence of a fresh variable from a join.** If `m₁` and `m₂` are independent and `m₃` is
independent of `m₁ ⊔ m₂`, the three are mutually independent.

Used in Lemma 8.9 ("`ξ'` a copy of `ξ` independent of `σ(𝓗, ξ)`") and in the proofs of
Lemmas 8.12, 9.6 and 9.16; with `indep_iSup_of_disjoint` it gives `m₁ ⊥ m₂ ⊔ m₃`. -/
def IndepJoin.Stmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m₁ m₂ m₃ : MeasurableSpace Ω), m₁ ≤ mΩ → m₂ ≤ mΩ → m₃ ≤ mΩ →
    Indep m₁ m₂ P → Indep m₃ (m₁ ⊔ m₂) P → iIndep ![m₁, m₂, m₃] P

/-- **Projections on independent σ-algebras commute.** For independent `(𝒢 i)` and integrable `X`,
`E[E[X | 𝒢_S] | 𝒢_T] = E[X | 𝒢_{S ∩ T}]`, where `𝒢_S = ⨆_{i ∈ S} 𝒢 i`. In particular the
operators `E[· | 𝒢_S]` commute.

Used in Steps 2 and 3 of the proof of Lemma 9.24 ("The projections commute by independence";
Step 3 with `CondExpComap`) and in the proofs of `EfronStein` and `EnergyGrouping`. -/
def CondExpIndepProjection.Stmt : Prop :=
  ∀ (Ω ι : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ), Integrable X P →
  ∀ 𝒢 : ι → MeasurableSpace Ω, (∀ i, 𝒢 i ≤ mΩ) → iIndep 𝒢 P →
  ∀ S T : Set ι,
    condExp (⨆ i ∈ T, 𝒢 i) P (condExp (⨆ i ∈ S, 𝒢 i) P X) =ᵐ[P]
      condExp (⨆ i ∈ S ∩ T, 𝒢 i) P X

/-- **Conditional expectation under a measurable map.** If `f` maps `(Ω, μ)` to `(Ω', ν)`, then
`E_μ[g ∘ f | f⁻¹(m)] = E_ν[g | m] ∘ f` almost surely.

Used in Step 3 of the proof of Lemma 9.24: a translation of the noise acts on each slab
separately, so the projection of the translated observable is the translate of the projection,
and two translations that agree on the retained slabs give the same projection. `ν` is bound
before `m`: after that binder `μ.map f` would be a measure on `m`. -/
def CondExpComap.Stmt : Prop :=
  ∀ (Ω Ω' : Type) [_mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Ω'), Measurable f →
    ∀ ν : Measure Ω', ν = μ.map f →
    ∀ g : Ω' → ℝ, Integrable g ν →
    ∀ m : MeasurableSpace Ω', m ≤ mΩ' →
      condExp (m.comap f) μ (g ∘ f) =ᵐ[μ] (condExp m ν g) ∘ f

/-- **Efron–Stein inequality**, σ-algebra form. For finitely many independent σ-algebras `𝒢 i` and
`X ∈ L²` measurable for their join,
`Var X ≤ ∑_j E[(X - E[X | 𝒢_{≠j}])²]`, where `𝒢_{≠j} = ⨆_{i ≠ j} 𝒢 i`.

Used in the proof of Lemma 8.6, in Section 9.4 and in the proof of Lemma 9.21 (the noise on the
time slabs `I_j`, with `NoiseIndependence` and `NoiseGeneration`). It is the case `B = univ` of
`EnergyGrouping`. -/
def EfronStein.Stmt : Prop :=
  ∀ (Ω ι : Type) [mΩ : MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ), MemLp X 2 P →
  ∀ 𝒢 : ι → MeasurableSpace Ω, (∀ i, 𝒢 i ≤ mΩ) → iIndep 𝒢 P →
    AEStronglyMeasurable[⨆ i, 𝒢 i] X P →
    variance X P ≤ ∑ j, ∫ ω, (X ω - condExp (⨆ i ≠ j, 𝒢 i) P X ω) ^ 2 ∂P

/-- **Grouping lowers the energy** (the ANOVA count of Step 2 of the proof of Lemma 9.24). Let
`(𝒢 i)` be finitely many independent σ-algebras, `X ∈ L²` measurable for their join,
`D_j = X - E[X | 𝒢_{≠j}]` the effect of `j`, and for a group `B` let `D_B = X - E[X | 𝒢_{Bᶜ}]`
and `E'_j = E[· | 𝒢_{Bᶜ ∪ {j}}]`.
Then `∑_{j∈B} E[(D_j - E'_j D_j)²] ≤ 2 (∑_{j∈B} E[D_j²] - E[D_B²])`.

Used in Steps 1 and 2 of the proof of Lemma 9.24 ("`∑_j ‖f_j - E'_j f_j‖² ≤ 2{𝓔_t(s) - 𝓔_t(Js)}`",
summed over the groups). -/
def EnergyGrouping.Stmt : Prop :=
  ∀ (Ω ι : Type) [mΩ : MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ), MemLp X 2 P →
  ∀ 𝒢 : ι → MeasurableSpace Ω, (∀ i, 𝒢 i ≤ mΩ) → iIndep 𝒢 P →
    AEStronglyMeasurable[⨆ i, 𝒢 i] X P →
  ∀ B : Finset ι,
    let D : ι → Ω → ℝ := fun j => X - condExp (⨆ i ≠ j, 𝒢 i) P X
    let DB : Ω → ℝ := X - condExp (⨆ i ∉ B, 𝒢 i) P X
    ∑ j ∈ B, ∫ ω, (D j ω - condExp (⨆ (i) (_ : i ∉ B ∨ i = j), 𝒢 i) P (D j) ω) ^ 2 ∂P ≤
      2 * ((∑ j ∈ B, ∫ ω, D j ω ^ 2 ∂P) - ∫ ω, DB ω ^ 2 ∂P)

/-- **Paley–Zygmund inequality.** For `Z ≥ 0` with finite mean and `0 ≤ θ ≤ 1`,
`(1 - θ)² (E Z)² ≤ P[Z > θ E Z] · E[Z²]`, in `[0, ∞]`.

Used in Step 1 of the proof of Lemma 8.4 ("`P[M > ½] ≥ 1/(4E[M²])`" for the mass `M` of mean one)
and in Step 1 of the proof of Lemma 8.5 (given `𝓗_J`, through `Freezing`). The finite mean is
needed: for `E Z = ∞` the right side can vanish. -/
def PaleyZygmund.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ≥0∞), AEMeasurable Z P → (∫⁻ ω, Z ω ∂P) ≠ ∞ →
  ∀ θ : ℝ≥0∞, θ ≤ 1 →
    (1 - θ) ^ 2 * (∫⁻ ω, Z ω ∂P) ^ 2 ≤
      P {ω | θ * (∫⁻ ω', Z ω' ∂P) < Z ω} * ∫⁻ ω, Z ω ^ 2 ∂P

/-- **Measurable choice of maximisers.** (i) On a nonempty compact set `K` of a finite-dimensional
real normed space, a function `F(ω, x)` measurable in `ω` and continuous in `x ∈ K` has a
measurable maximiser `X(ω) ∈ K`. (ii) On a countable set with a fixed enumeration `e`, if the
maximum is attained for every `ω`, the first maximiser is a measurable choice.

Used in Section 9.1 ("measurable choices of maxima, with ties resolved in a fixed order on
countable sets"), in the proofs of Lemmas 9.4 and 9.16, in Step 2 of the proof of Lemma 9.11
("Choose maximisers from the noise off `[k, k+3s]`": apply with that σ-algebra as the instance on
`Ω`) and in Step 3 of the proof of Lemma 9.15. -/
def MeasurableArgmax.Stmt : Prop :=
  (∀ (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : Set E),
      IsCompact K → K.Nonempty →
    ∀ F : Ω → E → ℝ, (∀ x ∈ K, Measurable fun ω => F ω x) → (∀ ω, ContinuousOn (F ω) K) →
      ∃ X : Ω → E, Measurable X ∧ ∀ ω, X ω ∈ K ∧ ∀ x ∈ K, F ω x ≤ F ω (X ω)) ∧
  ∀ (Ω ι : Type) [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
      (e : ι ↪ ℕ) (F : Ω → ι → ℝ),
    (∀ i, Measurable fun ω => F ω i) → (∀ ω, ∃ i, ∀ j, F ω j ≤ F ω i) →
      ∃ X : Ω → ι, Measurable X ∧
        (∀ ω j, F ω j ≤ F ω (X ω)) ∧ ∀ ω j, F ω j = F ω (X ω) → e (X ω) ≤ e j

end KPZ.Foundations
