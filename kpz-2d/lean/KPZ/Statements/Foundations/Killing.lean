module

public import KPZ.Defs.ValueAlong
public import KPZ.Statements.Sec05.Basic

/-!
# The attracted transfer as a solution of the mild equation, and the three killing identities

Source: Section 5.1 ((5.1) and the equation `∂_t f = 𝒟_t f` of the free transfer) and the proof
of Lemma 5.8 (the supermartingale `e^{-½n(n+1)I_t} ∫ 𝒫^w_{s,S-t} f dm̄_t^{⊗n}`, the martingale
with `e^{n𝒴_t}`, and `E[e^{-n𝓜_T - ½n²I_T} | H_0] = 1`).

Background for the statement `StoppedEnergy`. No supermartingale is named; the statements are
about expectations at the fixed time `T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **The killing bound and the two exponential identities.** Let `h` be a periodic
height, `0 < s`, `0 ≤ T`, `S = s + T`, `m̄_t = m_{S-t}(H_t)`, `H_t = flow 0 t h`, `𝒴_t =
F_{S-t}(H_t, 0) - F_S(h, 0)` and `I = ∫_0^T |m̄_t|²_w dt`. For a bounded measurable periodic test
`f` of `n` positions, `n ≥ 0`:
1. if `f ≥ 0`, `E[e^{-½n(n+1)I} ∫ f dm̄_T^{⊗n}] ≤ ∫ 𝒫^w_{s,S} f dm_S(h)^{⊗n}`;
2. `E[e^{n𝒴_T} ∫ f dm̄_T^{⊗n}] = ∫ 𝒫^w_{s,S} f dm_S(h)^{⊗n}`;
and 3. `E[e^{-ν𝒴_T - ½ν(ν+1)I}] = 1` for every real `ν`. All three variables are integrable.

Source: the proof of Lemma 5.8 (1: "the supermartingale"; 2: the martingale at `𝗓 = n`;
3: "`E[e^{-n𝓜_T - ½n²I_T} | H_0] = 1`", since `𝒴 = 𝓜 - ½I` gives `-ν𝒴 - ½ν(ν+1)I = -ν𝓜
- ½ν²I`). Conditional expectations given `H_0` are expectations at `h = H_0` (`FutureLaw`).
Differences: any `s > 0`, `T ≥ 0` (the paper `s ≥ 1`, `T ≤ 1`), `n ≥ 0`, real `ν`, measurable
tests. Used in Lemma 5.8 (`StoppedEnergy`) and Proposition 5.13. -/
def KillingBound.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ h : Height, IsPeriodic l h → ∀ s T : ℝ, 0 < s → 0 ≤ T →
    let m := fun t ω => maximiser (s + T - t) (flow η d v ξ 0 t h ω) 0
    let I := fun ω => ∫ t in (0 : ℝ)..T, pairing η d v l (m t ω) (m t ω)
    let Y := fun ω => valueAlong η d v ξ (s + T) T h 0 ω
    (∀ (n : ℕ) (f : (Fin n → Plane) → ℝ), Measurable f → (∃ C, ∀ X, |f X| ≤ C) →
      IsPeriodicTest l f →
      let mean := fun ω => ∫ X, f X ∂(Measure.pi fun _ : Fin n => m T ω)
      let start := ∫ Z, attractedTransfer η d v l s (s + T) f Z
        ∂(Measure.pi fun _ : Fin n => maximiser (s + T) h 0)
      (Integrable (fun ω => Real.exp (-(n * (n + 1) / 2 * I ω)) * mean ω) P ∧
        ((∀ X, 0 ≤ f X) → ∫ ω, Real.exp (-(n * (n + 1) / 2 * I ω)) * mean ω ∂P ≤ start)) ∧
      Integrable (fun ω => Real.exp (n * Y ω) * mean ω) P ∧
      ∫ ω, Real.exp (n * Y ω) * mean ω ∂P = start) ∧
    ∀ ν : ℝ, Integrable (fun ω => Real.exp (-(ν * Y ω) - ν * (ν + 1) / 2 * I ω)) P ∧
      ∫ ω, Real.exp (-(ν * Y ω) - ν * (ν + 1) / 2 * I ω) ∂P = 1

end KPZ.Foundations
