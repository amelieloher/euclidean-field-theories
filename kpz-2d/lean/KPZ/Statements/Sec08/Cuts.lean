module

public import KPZ.Statements.Window
public import KPZ.Defs.Sec08
public import KPZ.Statements.Sec08.Removal

/-!
# Lemma 8.6 (rough bounds) and Lemma 8.7 (cuts and joins)

The setting of Lemma 8.7 is in Section 8.5.

Lemma 8.7 is split: `CutsJoins.partIdentity` (the identities and (8.14), without the window) and
`CutsJoins.partBounds` (the bounds on `log Ξ` under (8.1)), which are used separately
((8.13) and (8.14) in Section 9.1, the proofs of Lemmas 9.3 and 9.5, Step 3 of the proof of
Lemma 9.11, Step 2 of the proof of Lemma 9.13, the proof of Lemma 9.16, Step 1 of the proof of
Proposition 9.17, Step 2 of the proof of Lemma 9.19, Step 3 of the proof of Lemma 10.2 and
Step 2 of the proof of Lemma 11.2; the tail in the proof of Lemma 9.6 and Step 3 of the proof of
Lemma 10.2).

Setting of Lemma 8.7 (Section 8.5): `k ≥ 1`, cut times
`s = r₀ < r₁ < … < r_{k+1} = t` with `r_j - r_{j-1} ≥ 2`, `𝔉_j = 𝔉^l_{r_{j-1}, r_j}`, `𝓡` the noise
on `⋃_j [r_{j-1} + 1, r_j - 1]`, `q₀` the density of `(X_{r₁}, …, X_{r_k})` under `P^{x,y}_{s,t}`,
`Y` the sampled path of `𝔉^l_{s,t}(x,y)`, `z₀ = x₀ = x`, `z_{k+1} = x_{k+1} = y`. Here the times are
`r : Fin (k+2) → ℝ`, `r 0 = s`, `r (last) = t`, and `𝔉_j` is indexed by `j : Fin (k+1)` (the piece
from `r j` to `r (j+1)`).

All statements assume a regular white noise (`IsRegularWhiteNoise`): (8.13) is a statement about
sampled paths and the noise in a region (the conditional mass `cutMass` integrates two-ended heights
at the random cut positions), and Sections 8 and 9 assume regular noise uniformly. Every white noise
has a regular version (`Foundations.RegularVersion`), so the statements lose nothing.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 8.6**, Rough bounds.

"Let `(d,v) ∈ 𝔉(C₀)`, `l ∈ [8,∞]` and `1 ≤ p < ∞`. For `t ≥ s + 2` and `x, y ∈ ℝ²`,
`-C(t-s) ≤ E[𝔉^l_{s,t}(x,y)] ≤ 0`, `‖𝔉^l_{s,t}(x,y) - E[𝔉^l_{s,t}(x,y)]‖_p ≤ C(p)√(t-s)`."

Form: `C` depends on `C₀, η`; `C(p)` is a function `Cp` of `p` chosen with `C` (depending on
`C₀, η`), which is the same as choosing `C(p)` after `p`. The `L^p` norm is Mathlib's `eLpNorm`
(in `[0, ∞]`). `E[𝔉]` is the Bochner integral of an integrable variable
(`Foundations.TwoEndedIntegrable`). `d ≤ l` is the standing assumption (Section 8.1). -/
def RoughBounds.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∃ (C : ℝ) (Cp : ℝ → ℝ), 0 < C ∧ (∀ p, 0 < Cp p) ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ s t : ℝ, s + 2 ≤ t → ∀ x y : Plane,
      -C * (t - s) ≤ (∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P) ∧
      (∫ ω, twoEndedHeight η d v ξ s t x y ω ∂P) ≤ 0 ∧
      ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => twoEndedHeight η d v ξ s t x y ω -
            (∫ ω', twoEndedHeight η d v ξ s t x y ω' ∂P)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cp p * Real.sqrt (t - s))

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The conditional mass at the cuts, `∫ q₀(z) ∏_j e^{𝔉_j(z_{j-1}, z_j)} dz` over the inner
positions `z ∈ (ℝ²)^k`, in `[0, ∞]`, at the sample point `ω`.

Lemma 8.7: "`E[e^{𝔉^l_{s,t}(x,y)} | 𝓡] = ∫ q₀(z) ∏_j e^{𝔉_j(z_{j-1}, z_j)} dz`". The
statements use it as the explicit version of `E[e^{𝔉} | 𝓡]`; `Ξ = e^{𝔉}/cutMass`. -/
def cutMass (ξ : NoiseSpace l → Ω → ℝ) {k : ℕ} (r : Fin (k + 2) → ℝ) (x y : Plane) (ω : Ω) :
    ℝ≥0∞ :=
  ∫⁻ z : Fin k → Plane, ENNReal.ofReal (bridgeCutDensity r x y z) *
    ∏ j : Fin (k + 1), ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
      (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω))

/-- The σ-algebra `𝓡` of the noise on `⋃_j [r_{j-1} + 1, r_j - 1]` (Section 8.5). -/
@[instance_reducible]
def cutSigma (ξ : NoiseSpace l → Ω → ℝ) {k : ℕ} (r : Fin (k + 2) → ℝ) : MeasurableSpace Ω :=
  noiseSigma ξ ((⋃ j : Fin (k + 1), Set.Icc (r j.castSucc + 1) (r j.succ - 1)) ×ˢ Set.univ)

/-- **Lemma 8.7, identities.**

"`E[e^{𝔉^l_{s,t}(x,y)} | 𝓡] = ∫ q₀(z) ∏_j e^{𝔉_j(z_{j-1}, z_j)} dz`, and for every probability
density `q` on `(ℝ²)^k` measurable with respect to `𝓡`
`E_*[(q/q₀)(Y_{r₁}, …, Y_{r_k})
 exp(𝔉^l_{s,t}(x,y) - ∑_{j=1}^{k+1} 𝔉_j(Y_{r_{j-1}}, Y_{r_j})) | 𝓡] = 1`.
The ratio `Ξ = e^{𝔉^l_{s,t}(x,y)}/E[e^{𝔉^l_{s,t}(x,y)} | 𝓡]` is the product `∏_{j=1}^k Ξ_j` of the
ratios of the successive removals of the noise within time one of the cuts, and for all
`x₁, …, x_k ∈ ℝ²`
`𝔉^l_{s,t}(x,y) ≥ ∑_{j=1}^{k+1} 𝔉_j(x_{j-1}, x_j) + log q₀(x₁, …, x_k) - k/6 + log Ξ`."

Differences of form:
* `E[e^𝔉 | 𝓡]` has the explicit version `cutMass`: it is a.e. equal to an `𝓡`-measurable function
  and has the same integral as `e^𝔉` over every `𝓡`-measurable set. `Ξ := e^𝔉 / cutMass`.
* (8.13): conditional expectations under `P_*` given `𝓡` (on the first coordinate) equal to one
  are stated as `∫_{B × Paths} (…) dP_* = P(B)` for `𝓡`-measurable `B` (`P_*` has first marginal
  `P`). The density `q` may be random: `(ω, z) ↦ q(ω, z)` is `𝓡 ⊗ Borel`-measurable with
  `∫ q(ω, ·) = 1` almost surely. Values in `[0, ∞]`; `q₀ > 0`.
* "the product of the ratios of the successive removals": the mass left after removing the middle
  halves `[r_j - 1, r_j + 1]` of `[r_j - 2, r_j + 2]`, `j = 1, …, k`, from the active set
  `[s+1, t-1]` equals `cutMass` almost surely; the product telescopes to `e^𝔉 / cutMass`.
* (8.14) holds almost surely, simultaneously for all `x₁, …, x_k`, with
  `log Ξ = 𝔉 - log cutMass`.
* No window is needed (Lemma 8.7 assumes (8.1) only for the last sentence). -/
def CutsJoins.partIdentity.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (k : ℕ), 1 ≤ k → ∀ r : Fin (k + 2) → ℝ, (∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ) →
    ∀ x y : Plane,
      let s := r 0
      let t := r (Fin.last (k + 1))
      let F : Ω → ℝ := twoEndedHeight η d v ξ s t x y
      (∃ g : Ω → ℝ≥0∞, Measurable[cutSigma ξ r] g ∧ cutMass η d v ξ r x y =ᵐ[P] g ∧
        ∀ B : Set Ω, MeasurableSet[cutSigma ξ r] B →
          (∫⁻ ω in B, ENNReal.ofReal (Real.exp (F ω)) ∂P) = ∫⁻ ω in B, g ω ∂P) ∧
      (∀ q : Ω → (Fin k → Plane) → ℝ≥0∞,
        Measurable[(cutSigma ξ r).prod inferInstance] (Function.uncurry q) →
        (∀ᵐ ω ∂P, (∫⁻ z, q ω z) = 1) →
        ∀ B : Set Ω, MeasurableSet[cutSigma ξ r] B →
          (∫⁻ p in B ×ˢ Set.univ,
              q p.1 (fun i => p.2 (r i.castSucc.succ)) /
                ENNReal.ofReal (bridgeCutDensity r x y (fun i => p.2 (r i.castSucc.succ))) *
              ENNReal.ofReal (Real.exp (F p.1 - (∑ j : Fin (k + 1),
                twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
                  (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1)))
            ∂sampledLaw η d v P ξ (Set.Icc (s + 1) (t - 1)) s t
              (Kernel.const Ω (Measure.dirac (x, y)))) =
            P B) ∧
      (∀ᵐ ω ∂P, mass η d v ξ (Set.Icc (s + 1) (t - 1) \
          ⋃ i : Fin k, Set.Icc (r i.castSucc.succ - 1) (r i.castSucc.succ + 1)) s t
          (Kernel.const Ω (Measure.dirac (x, y))) ω = cutMass η d v ξ r x y ω) ∧
      ∀ᵐ ω ∂P, ∀ xs : Fin k → Plane,
        (∑ j : Fin (k + 1), twoEndedHeight η d v ξ (r j.castSucc) (r j.succ)
            (cutPositions x y xs j.castSucc) (cutPositions x y xs j.succ) ω) +
          Real.log (bridgeCutDensity r x y xs) - k / 6 +
          (F ω - Real.log (cutMass η d v ξ r x y ω).toReal) ≤ F ω

/-- **Lemma 8.7, bounds.**

"If `(d,v) ∈ 𝔉(C₀)`, then `E[|log Ξ|] ≤ Ck` and `P[|log Ξ| > z] ≤ Ck e^{-z/k}` for `z ≥ 0`."

Form: `log Ξ = 𝔉^l_{s,t}(x,y) - log cutMass` (see `partIdentity`); `l ∈ [8, ∞]` and `d ≤ l` from
the conventions (Section 8.1). `C` depends on `C₀, η`. The mean is a lower Lebesgue
integral. -/
def CutsJoins.partBounds.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ : ℝ), 1 ≤ C₀ → ∃ C : ℝ, 0 < C ∧
  ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (k : ℕ), 1 ≤ k → ∀ r : Fin (k + 2) → ℝ, (∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ) →
    ∀ x y : Plane,
      let logΞ : Ω → ℝ := fun ω =>
        twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) x y ω -
          Real.log (cutMass η d v ξ r x y ω).toReal
      (∫⁻ ω, ENNReal.ofReal |logΞ ω| ∂P) ≤ ENNReal.ofReal (C * k) ∧
      ∀ z : ℝ, 0 ≤ z → P {ω | z < |logΞ ω|} ≤ ENNReal.ofReal (C * k * Real.exp (-z / k))

end KPZ
