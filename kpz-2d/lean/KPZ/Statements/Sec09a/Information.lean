module

public import KPZ.Defs.Sec09a.Information
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Background statements on entropy and mutual information

Section 9.1: "We use the chain rule and monotonicity under maps [Cover–Thomas, Chapters 2
and 8], and the Donsker–Varadhan inequality [Dupuis–Ellis, Section 1.4], first for general `X` and
then for `X = 1_E log(1/P[E])`: (9.2)
`E'[X] ≤ KL(P' ‖ P) + log E[e^X]`, `P'[E] log(1/P[E]) ≤ KL(P' ‖ P) + log 2`.
For `Z` in `ℤ²`, comparison with weights `exp(-|z|²/(1 + E[|Z|²]))` gives
`Ent(Z) ≤ C + log(1 + E[|Z|²])`."

Each statement is a proposition `<Name>.Stmt`, proved in `KPZ/Proofs`; nothing is assumed. Discrete
variables take values in countable types with measurable singletons. The σ-fields `𝒜, 𝒢` are
sub-σ-fields of the ambient one.

| Statement | Paper |
|---|---|
| `CondLawDiscreteCharacterization` | `condLawDiscrete` is a conditional law |
| `CondMutualInfoChainRule` | chain rule, in the σ-field and in the variable |
| `CondMutualInfoMapLe` | monotonicity under maps (with side information measurable for `𝒢`) |
| `CondMutualInfoLeEntropy` | `I(X; 𝒜 | 𝒢) ≤ Ent(X)` |
| `EntropyInequality` | (9.2), both inequalities (Donsker–Varadhan) |
| `EntropyLatticeLe` | `Ent(Z) ≤ C + log(1 + E|Z|²)` for `Z ∈ ℤ²` |
| `CondMutualInfoRedraw` | information = relative entropy of the joint law to a redraw |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace KPZ

/-- **The conditional law of a discrete variable.** For a measurable `X` with values
in a countable type with measurable singletons, a probability measure `μ` and a sub-σ-field
`𝒢 ≤ mΩ`, `condLawDiscrete μ 𝒢 X` is a conditional law of `X` given `𝒢`: it is a probability
measure for almost every `ω`, `ω ↦ P[X ∈ A | 𝒢](ω)` is `𝒢`-measurable for every `A`, and
`∫_B P[X ∈ A | 𝒢] dμ = μ(B ∩ {X ∈ A})` for every `𝒢`-event `B` (every `A ⊆ α` is measurable).

Used in Section 9.1 ("`I(X; X' | X'')` … averaged over `X''`"). -/
def CondLawDiscreteCharacterization.Stmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α : Type) [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (X : Ω → α), Measurable X → ∀ 𝒢 : MeasurableSpace Ω, 𝒢 ≤ mΩ →
      (∀ᵐ ω ∂μ, IsProbabilityMeasure (condLawDiscrete μ 𝒢 X ω)) ∧
      (∀ A : Set α, Measurable[𝒢] fun ω => condLawDiscrete μ 𝒢 X ω A) ∧
      ∀ (A : Set α) (B : Set Ω), MeasurableSet[𝒢] B →
        (∫⁻ ω in B, condLawDiscrete μ 𝒢 X ω A ∂μ) = μ (B ∩ X ⁻¹' A)

/-- **Chain rule.** For discrete `X, X'` and sub-σ-fields `𝒜, 𝒜', 𝒢`:
`I(X; 𝒜 ∨ 𝒜' | 𝒢) = I(X; 𝒜 | 𝒢) + I(X; 𝒜' | 𝒜 ∨ 𝒢)` and
`I((X, X'); 𝒜 | 𝒢) = I(X; 𝒜 | 𝒢) + I(X'; 𝒜 | 𝒢 ∨ σ(X))`, in `[0, ∞]`.

Section 9.1 ("We use the chain rule"); used in the proofs of Lemma 9.5 and Lemma 9.13
(Steps 4 and 6). -/
def CondMutualInfoChainRule.Stmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α β : Type) [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (X : Ω → α) (X' : Ω → β), Measurable X → Measurable X' →
    ∀ 𝒜 𝒜' 𝒢 : MeasurableSpace Ω, 𝒜 ≤ mΩ → 𝒜' ≤ mΩ → 𝒢 ≤ mΩ →
      condMutualInfo μ X (𝒜 ⊔ 𝒜') 𝒢 =
          condMutualInfo μ X 𝒜 𝒢 + condMutualInfo μ X 𝒜' (𝒜 ⊔ 𝒢) ∧
        condMutualInfo μ (fun ω => (X ω, X' ω)) 𝒜 𝒢 =
          condMutualInfo μ X 𝒜 𝒢 +
            condMutualInfo μ X' 𝒜 (𝒢 ⊔ MeasurableSpace.comap X inferInstance)

/-- **Monotonicity under maps.** For discrete `X`, a discrete `Z` measurable for `𝒢` and any
`g`, `I(g(X, Z); 𝒜 | 𝒢) ≤ I(X; 𝒜 | 𝒢)`. (`Z` constant gives `I(g(X); 𝒜 | 𝒢) ≤ I(X; 𝒜 | 𝒢)`.)

Section 9.1 ("monotonicity under maps"); used in the proof of Lemma 9.5 ("the displacement and
`U_{k+s}` determine the pair") and in Step 6 of the proof of Lemma 9.13. Information about a
variable that `𝒢` already partly determines is used through the side information `Z`.

`Measurable X` is measurability for the ambient σ-field `mΩ`, so it stands before `∀ 𝒜 𝒢`: after
that binder it would mean `Measurable[𝒢] X`, and both sides would be `0`. -/
def CondMutualInfoMapLe.Stmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α β γ : Type) [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    (X : Ω → α) (Z : Ω → β) (g : α × β → γ), Measurable X →
    ∀ 𝒜 𝒢 : MeasurableSpace Ω, 𝒜 ≤ mΩ → 𝒢 ≤ mΩ → Measurable[𝒢] Z →
      condMutualInfo μ (fun ω => g (X ω, Z ω)) 𝒜 𝒢 ≤ condMutualInfo μ X 𝒜 𝒢

/-- **Information is at most entropy.** `I(X; 𝒜 | 𝒢) ≤ Ent(X)` for discrete `X`.

Used in the proofs of Lemma 9.5 and of Lemma 9.13 (Step 6): the informations are bounded by
entropies. -/
def CondMutualInfoLeEntropy.Stmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α : Type) [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] (X : Ω → α),
    Measurable X → ∀ 𝒜 𝒢 : MeasurableSpace Ω, 𝒜 ≤ mΩ → 𝒢 ≤ mΩ →
      condMutualInfo μ X 𝒜 𝒢 ≤ discreteEntropy μ X

/-- **Donsker–Varadhan**, (9.2). For probability measures `P'` and `P` with
`KL(P' ‖ P) < ∞`:
(1) if `X` is measurable and `E[e^X] < ∞`, then the positive part of `X` is `P'`-integrable and
`E'[X] ≤ KL(P' ‖ P) + log E[e^X]` (for `P'`-integrable `X`; the bound on `E'[X⁺]` holds
in general);
(2) for every measurable event `E`, `P'[E] log(1/P[E]) ≤ KL(P' ‖ P) + log 2`.

In (1) the integrability clause makes the Bochner integral meaningful: the
inequality is stated for the positive part (the paper's inequality applied to `X⁺`), and for `X`
itself when it is `P'`-integrable. (2) is stated for `P[E] > 0`; if `P[E] = 0` then `P'[E] = 0` by
absolute continuity and the paper's left side is `0 · ∞ = 0`. -/
def EntropyInequality.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P P' : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'], klDiv P' P ≠ ⊤ →
    (∀ X : Ω → ℝ, Measurable X → Integrable (fun ω => Real.exp (X ω)) P →
      Integrable (fun ω => max (X ω) 0) P' ∧
      (∫ ω, max (X ω) 0 ∂P') ≤
        (klDiv P' P).toReal + Real.log (∫ ω, Real.exp (max (X ω) 0) ∂P) ∧
      (Integrable X P' →
        (∫ ω, X ω ∂P') ≤ (klDiv P' P).toReal + Real.log (∫ ω, Real.exp (X ω) ∂P))) ∧
    ∀ E : Set Ω, MeasurableSet E → 0 < P.real E →
      P'.real E * Real.log (1 / P.real E) ≤ (klDiv P' P).toReal + Real.log 2

/-- **Entropy of a point of `ℤ²`.** There is an absolute constant `C` with
`Ent(Z) ≤ C + log(1 + E[|Z|²])` for every `ℤ²`-valued variable `Z` with `E[|Z|²] < ∞`.

Section 9.1: "For `Z` in `ℤ²`, comparison with weights `exp(-|z|²/(1 + E[|Z|²]))` gives
`Ent(Z) ≤ C + log(1 + E[|Z|²])`." Here `|Z|² = Z₀² + Z₁²`. -/
def EntropyLatticeLe.Stmt : Prop :=
  ∃ C : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → (Fin 2 → ℤ)), Measurable Z →
    Integrable (fun ω => ∑ j, ((Z ω j : ℝ)) ^ 2) μ →
      discreteEntropy μ Z ≤
        ENNReal.ofReal (C + Real.log (1 + ∫ ω, (∑ j, ((Z ω j : ℝ)) ^ 2) ∂μ))

/-- **Information and redraws.** Let `X` be discrete, and let `A : Ω → 𝒮_A` and `G : Ω → 𝒮_G` be
measurable variables in arbitrary measurable spaces with `A` independent of `G`. Then
`I(X; σ(A) | σ(G))` is the relative entropy of the joint law of `((G, X), A)` with respect to the
law in which `A` is redrawn independently of `(G, X)`:
`I(X; σ(A) | σ(G)) = KL(law(G, X, A) ‖ law(G, X) ⊗ law(A))`.

Used in the proof of Lemma 9.6: "The relative entropy of the original joint law with respect to
this redraw is `I_i`, since at fixed `k` the crossing noise is independent of the past", and in
Step 2 of the proofs of Lemma 9.11 and Lemma 9.15. The noise on a region is such an `A` with
values in `H → ℝ` (product σ-field). -/
def CondMutualInfoRedraw.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α : Type) [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (SA SG : Type) [mA : MeasurableSpace SA] [mG : MeasurableSpace SG]
    (X : Ω → α) (A : Ω → SA) (G : Ω → SG),
    Measurable X → Measurable A → Measurable G → IndepFun G A μ →
      condMutualInfo μ X (mA.comap A) (mG.comap G) =
        klDiv (μ.map fun ω => ((G ω, X ω), A ω))
          ((μ.map fun ω => (G ω, X ω)).prod (μ.map A))

end KPZ
