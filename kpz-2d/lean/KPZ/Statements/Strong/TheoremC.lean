module

public import KPZ.Defs.Strong.Units
public import KPZ.Statements.Sec11.TheoremC

/-!
# Paper 2, Theorem C: uniqueness in every strong limit, in units of `R_*`

Source: `paper-strong/sections/01-introduction.tex:190–204` (strong limits), `:217–225` (`t.C`),
and Section 8.1 (`paper-strong/sections/08-limits.tex`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

/-- A strong limit in units of `R_*`, for strengths `v ≤ V`.

Paper 2, `01-introduction.tex:204`: "We consider sequences `v ≤ V`, `T → ∞` and `L` with
`L/𝓇(T) → ∞`. The strength `v` may vary along the sequence, and may tend to zero. Every such sequence
has a subsequence along which `(𝓛^T, h^T)` converges in law, at finitely many times and locally
uniformly in space. The limit `(𝓛, h)` ... We call it a strong limit." The units are those of
`R_*` (`01-introduction.tex:77`): cutoff `ε = e^{-2π/v}`.

Lean form: `(𝓛, h)` is a limit (`StrongLimitAlong`, which includes `T → ∞` and `L/𝓇(T) → ∞` as
`IsJointScaling`) along a sequence of stationary solutions (`StationaryScale`) with cutoff
`starCutoff v` and `v ≤ V`. The sequence type carries a two-sided window; with the cutoff
`e^{-2π/v}` and `v ≤ V` the window `𝔉_±(max V 1)` always holds (`starWindow`), so the window
field is no restriction. This is `IsExitStrongLimit` (`Statements/Sec11/TheoremC.lean`) with
`starCutoff` in place of `exitCutoff`. -/
def IsStarStrongLimit (η : Mollifier) (V : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → Landscape × LimitHeight) : Prop :=
  ∃ S : ℕ → StationaryScale η (max V 1), StrongLimitAlong P Z S ∧
    ∀ n, (S n).d = starCutoff (S n).v ∧ (S n).v ≤ V

/-- **Theorem C of paper 2** (Uniqueness of the stationary height in every strong limit).

`paper-strong/sections/01-introduction.tex:217–225`: "Let `(𝓛, h)` be a strong limit. Almost
surely, for every compact set `E ⊂ ℝ × ℝ²` and every continuous `f` with `f(x) = o(|x|)` as
`|x| → ∞` there is `T₀ < ∞` such that `h^{f,T}_t(x) - h^{f,T}_0(0) = h_t(x)` for all `(t,x) ∈ E`
and `T ≥ T₀`. For each `E` there are `C, c > 0`, which do not depend on the strong limit, such that
for every `S ≥ C`, with probability at least `1 - CS^{-c}`, the identity (e.attraction) holds for
all `T ≥ S` and all continuous `f` with `|f(x) - f(0)| ≤ T^{1/50}(1+|x|)^{9/10}`. Consequently
the law of `h₀` is the only law on continuous functions `f` with `f(0) = 0` and `f(x) = o(|x|)`
that is invariant, modulo constants, under the map `f ↦ max_y {f(y) + 𝓛_{0,1}(y, ·)}` with `𝓛`
independent of `f`. Moreover the law of `𝓛` determines the law of `(𝓛, h)`."

Lean form: the four conclusions are those of Theorem C for the strong limits at the exit radius
(`KPZ.Proofs.theoremC`, `Proofs/TheoremC.lean`), with the same predicates (`AttractsSublinearPerturbations`, `AttractsOn`,
`HasAttractionGrowth`, `IsLimitInvariantLaw`), for every strong limit in units of `R_*` with
`v ≤ V` (`IsStarStrongLimit`). The constants `C, c` depend on `η`, `V` and `E` only ("constants
depend only on `V` and `ρ`", `02-setting.tex:5`). The probability bound is stated for every
`S ≥ 1`, which contains the paper's `S ≥ C`. -/
def TheoremC.Stmt : Prop :=
  ∀ η : Mollifier, ∀ V : ℝ, 0 < V →
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
      ∀ᵐ ω ∂P, AttractsSublinearPerturbations (Z ω).1 (Z ω).2 0) ∧
    (∀ E : Set (ℝ × Plane), IsCompact E → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
        ∀ S ≥ (1 : ℝ), ∃ A : Set Ω, NullMeasurableSet A P ∧
          P Aᶜ ≤ ENNReal.ofReal (C * S ^ (-c)) ∧
          ∀ ω ∈ A, ∀ T ≥ S, ∀ f : Height, HasAttractionGrowth T f →
            AttractsOn (Z ω).1 (Z ω).2 E T f) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
      let μ := P.map (fun ω => limitHeightSlice (Z ω).2 0)
      IsLimitInvariantLaw (limitUnitLaw P Z) IsSublinear μ ∧
      ∀ ν, IsLimitInvariantLaw (limitUnitLaw P Z) IsSublinear ν → ν = μ) ∧
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
      (Z : Ω → Landscape × LimitHeight) (Z' : Ω' → Landscape × LimitHeight),
      IsStarStrongLimit η V P Z → IsStarStrongLimit η V P' Z' →
      P.map (fun ω => (Z ω).1) = P'.map (fun ω => (Z' ω).1) → P.map Z = P'.map Z'

end KPZ.Strong
