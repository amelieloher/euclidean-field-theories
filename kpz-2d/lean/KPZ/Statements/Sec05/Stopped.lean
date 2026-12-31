module

public import KPZ.Statements.Sec05.Basic
public import KPZ.Defs.ValueAlong

/-!
# Lemma 5.8: stopping at a fixed energy

Uses: Lemma 5.2 with (5.4) at `𝗓 = 0` and `𝗓 = n` (`ValueAlongFlow.Stmt`; the tool
`KPZ.Foundations.KillingBound` states the three facts needed in exactly this form).

Used by.
* Proposition 5.10 (Step 4 of the proof): first part with `s = 1`, `S = 1 + T`, `n = 2q` positions
  and `f(X) = ∏_{a ≤ q} ρ_D(x_{2a-1} - x_{2a})`, so `∫f dm̄_T^{⊗n} = R_D(m̄_T)^q`.
* Proposition 5.13 (Step 3 of the proof): second part with `k = n`,
  `φ(X) = g(X)(w - w_D)(x_1 - x_2)`.

No stopping time is used: "stopping" is the event `𝓔` at the fixed time `T`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- The tensor square `φ ⊗ φ` of a test of `k` positions, a test of `k + k` positions.

Used in Lemma 5.8 and in Step 2 of the proof of Proposition 5.13, (5.12). -/
def tensorSquare {k : ℕ} (φ : (Fin k → Plane) → ℝ) (X : Fin (k + k) → Plane) : ℝ :=
  φ (fun i => X (Fin.castAdd k i)) * φ (fun i => X (Fin.natAdd k i))

/-- **Lemma 5.8** (Stopping at a fixed energy).

"Let `n ≥ 1`, `s ≥ 1`, `0 < T ≤ 1` and `S = s + T`, let `m̄_t` be as in Lemma 5.2, and let `𝓔` be
the event `∫_0^T |m̄_t|²_w dt < 1/(n(n+1))`. For every continuous `f ≥ 0` on `𝕋_l^n`,
`E[1_𝓔 ∫f dm̄_T^{⊗n} | H_0] ≤ 2∫𝒫^w_{s,S}f dm̄_0^{⊗n}`. If `n = 2k` and `φ` is a continuous
real function on `𝕋_l^k`, then `∫𝒫^w_{s,S}(φ⊗φ) dm̄_0^{⊗n} ≥ 0` and
`E[1_𝓔 |∫φ dm̄_T^{⊗k}| | H_0] ≤ 2(∫𝒫^w_{s,S}(φ⊗φ) dm̄_0^{⊗n})^{1/2}`."

Differences of form:
* `H_0 = h` is a fixed periodic height, and the conditional expectation is the expectation over the
  noise (`FutureLaw`). Here `m̄_0 = m_S(h)` and `m̄_T = m_s(H_T)`.
* Tests are bounded, measurable and periodic, instead of continuous.
* Parameters `0 < d ≤ l < ∞`, `0 ≤ v`, every `s > 0` and `T > 0` (the paper: `0 < d ≤ 1 ≤ l`,
  `v > 0`, `s ≥ 1`, `T ≤ 1`; the proof uses no bound on `s` or `T`).
* Left sides are Lebesgue integrals over `𝓔` in `[0, ∞]`. `n = 2k` is written `k + k` for the
  positions of `φ ⊗ φ` (`tensorSquare`). -/
def StoppedEnergy.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ h : Height, IsPeriodic l h → ∀ s T : ℝ, 0 < s → 0 < T →
    let m := fun t ω => maximiser (s + T - t) (flow η d v ξ 0 t h ω) 0
    let mT := fun ω => maximiser s (flow η d v ξ 0 T h ω) 0
    let E := fun n : ℕ => {ω | ∫ t in (0 : ℝ)..T, pairing η d v l (m t ω) (m t ω) <
      1 / ((n : ℝ) * (n + 1))}
    (∀ n : ℕ, 1 ≤ n → ∀ f : (Fin n → Plane) → ℝ, Measurable f → (∃ C, ∀ X, f X ≤ C) →
      (∀ X, 0 ≤ f X) → IsPeriodicTest l f →
      ∫⁻ ω in E n, ENNReal.ofReal (∫ X, f X ∂Measure.pi fun _ => mT ω) ∂P ≤
        ENNReal.ofReal (2 * ∫ Z, attractedTransfer η d v l s (s + T) f Z
          ∂Measure.pi fun _ => maximiser (s + T) h 0)) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ φ : (Fin k → Plane) → ℝ, Measurable φ → (∃ C, ∀ X, |φ X| ≤ C) →
      IsPeriodicTest l φ →
      let Q := ∫ Z, attractedTransfer η d v l s (s + T) (tensorSquare φ) Z
        ∂Measure.pi fun _ => maximiser (s + T) h 0
      0 ≤ Q ∧
      ∫⁻ ω in E (2 * k), ENNReal.ofReal |∫ X, φ X ∂Measure.pi fun _ => mT ω| ∂P ≤
        ENNReal.ofReal (2 * Real.sqrt Q)

end KPZ
