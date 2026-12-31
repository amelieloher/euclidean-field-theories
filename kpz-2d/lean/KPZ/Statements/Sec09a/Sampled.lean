module

public import KPZ.Defs.Sec09a.Crossing
public import KPZ.Statements.Window

/-!
# Boxes, sampled crossings, prescribed ends and short attachments

Lemma 9.4, Lemma 9.5, Lemma 9.6 and Lemma 9.7.

Conventions as in `Sec09a/Deficit.lean`: parameters `(d, v) ∈ 𝔉_±(Cw)` on the plane, constants
depending on `Cw`, `η` and the named parameters; the paper's own `C₀` of these lemmas keeps its
name.

The sampled cut (Section 9.2): `Y` is the sampled path of `𝔉_N` under
`P_* = heightSampledLaw … N`, and `k` is uniform on a run `a, …, a+n-1` with `IsCutRun N a n`,
independent of the noise and of `Y`; `E_*` is the average `runAverage a n` of integrals against
`P_*`. `B_N = Â*(N) + log N`.

"A law `P'` of `ξ_{[0,u]}`" (Lemma 9.6, Lemma 9.7) is a probability measure `P'` on the same
sample space `Ω`, under which the same `ξ` is evaluated: the conclusions are about
`KL(P' ‖ P)` and `E'[𝔉_u]` only, which is all their uses take (Lemma 9.2(a) is stated for such
`P'`). A law of the noise on `[0,u]` with finite relative entropy is of this form (density a
function of the noise on `[0,u]`).

The noise is a regular white noise (`IsRegularWhiteNoise`). The proofs evaluate the noise at
random arguments (sampled paths, positions at random cuts, redraws and splices of the noise), and
only for a regular noise do such evaluations not depend on the version of the noise. Nothing is
lost: every white noise has a regular version with the same finite-dimensional laws
(`Foundations.RegularVersion`), and the laws of the heights are the same for both
(`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.4** (Boxes, from above).

"For every `C₀ ≥ 1` there are `C, c > 0`, depending on `C₀`, `u⋆` and `η`, with the following
property. Let `t ≥ 4` and `B ≥ 1` be reals with `Â(t) + log t ≤ C₀B`, and let `U₁, U₂ ⊂ ℝ²` be
closed squares of side at most `√(tB)`. Then for `z ≥ 0`
`P[max_{x∈U₁, y∈U₂} 𝔉_{0,t}(x,y) > γ̄t + zB] ≤ Ce^{-cz}`."

Lean form: squares are axis-parallel (`closedSquare c a`, side `a`); the event that the maximum
exceeds the level is written as "some `(x, y)` exceeds it" (the maximum of the continuous field is
attained), so no supremum is formed; `P.real` of this event (a measurable event, by continuity). -/
def BoxUpper.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ t B : ℝ, 4 ≤ t → 1 ≤ B → hatGrowthSize η d v P ξ t + Real.log t ≤ C₀ * B →
  ∀ (c₁ c₂ : Plane) (a₁ a₂ : ℝ), 0 ≤ a₁ → a₁ ≤ Real.sqrt (t * B) → 0 ≤ a₂ →
    a₂ ≤ Real.sqrt (t * B) →
  ∀ z : ℝ, 0 ≤ z →
    P.real {ω | ∃ x ∈ closedSquare c₁ a₁, ∃ y ∈ closedSquare c₂ a₂,
        velocity η d v P ξ * t + z * B < twoEndedHeight η d v ξ 0 t x y ω} ≤
      C * Real.exp (-(c * z))

/-- **The bound (9.4)** in the proof of Lemma 9.4. It is an intermediate statement, used in the
proofs of Lemma 9.4 and Lemma 9.15 (Step 1: "Apply (9.4) with `t = s̄`, `B = b` and `C₀ = 257`").

"By shear we centre both squares at the origin. Let `M` be the maximum on their product of
`𝔉_{t,2t}` … Allowing `log Ξ ≥ -u` gives, for `u ≥ 0`,
`(7/8) P[M > γ̄t + CB + 2u] ≤ P[𝔉_{3t} > 3γ̄t + u] + Ce^{-u/2}`."

Lean form: in the setting of Lemma 9.4 (same hypotheses, squares `closedSquare cᵢ aᵢ` of side at
most `√(tB)`), with `C` depending on `C₀`. The maximum is over the squares at their given place
and of `𝔉_{0,t}` in place of `𝔉_{t,2t}`: by (8.8) (time shift and shear,
`Foundations.TwoEndedInvariance`) the field `(x, y) ↦ 𝔉_{t,2t}(x, y)` on the centred squares has
the law of `(x, y) ↦ 𝔉_{0,t}(x, y)` on the given ones, so the two forms are equivalent. "`M`
exceeds the level" is "some `(x, y)` exceeds it", as in `BoxUpper`. -/
def ThreefoldMax.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ t B : ℝ, 4 ≤ t → 1 ≤ B → hatGrowthSize η d v P ξ t + Real.log t ≤ C₀ * B →
  ∀ (c₁ c₂ : Plane) (a₁ a₂ : ℝ), 0 ≤ a₁ → a₁ ≤ Real.sqrt (t * B) → 0 ≤ a₂ →
    a₂ ≤ Real.sqrt (t * B) →
  ∀ u : ℝ, 0 ≤ u →
    7 / 8 * P.real {ω | ∃ x ∈ closedSquare c₁ a₁, ∃ y ∈ closedSquare c₂ a₂,
        velocity η d v P ξ * t + C * B + 2 * u < twoEndedHeight η d v ξ 0 t x y ω} ≤
      P.real {ω | 3 * velocity η d v P ξ * t + u < twoEndedHeight η d v ξ 0 (3 * t) 0 0 ω} +
        C * Real.exp (-u / 2)

/-- **Lemma 9.5 (i)** (A sampled interval).

"Let `4 ≤ s ≤ N/16` be an integer and `B_N = Â*(N) + log N`. (i)
`|E_*[𝔉°_{k,k+s}(Y_k, Y_{k+s})] - γ̄s| ≤ C(log N + B_N s/N)`."

Setting of Section 9.2 (module docstring). Lean form: the integrability of each
`𝔉°_{k,k+s}(Y_k, Y_{k+s})` under `P_*` is part of the conclusion (in the proof: "All pieces
are integrable"), so that the mean is not Lean's junk value. Parts (i) and (ii) are used
separately and split. -/
def SampledInterval.partI.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ N a n : ℕ, IsCutRun N a n → ∀ s : ℕ, 4 ≤ s → 16 * s ≤ N →
    (∀ k ∈ Finset.Ico a (a + n), Integrable (fun p : Ω × Path =>
        freeHeight η d v ξ k ((k + s : ℕ) : ℝ) (p.2 k) (p.2 ((k + s : ℕ) : ℝ)) p.1)
      (heightSampledLaw η d v P ξ N)) ∧
    |runAverage a n (fun k => ∫ p : Ω × Path,
        freeHeight η d v ξ k ((k + s : ℕ) : ℝ) (p.2 k) (p.2 ((k + s : ℕ) : ℝ)) p.1
          ∂heightSampledLaw η d v P ξ N) - velocity η d v P ξ * s| ≤
      C * (Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * s / N)

/-- **Lemma 9.5(ii)** (A sampled interval).

"(ii) If `i ≥ 0` is an integer with `s log(2 + 4^{-i}NA(N)) ≤ N`, then
`I_i := I([Y_k]_i, [Y_{k+s}]_i ; ξ_{[k,k+s]} | ξ_{[0,k]}, k)`
`≤ C + log(1 + 4^{-i}E_*[|Y_{k+s}-Y_k|²])`,
and the same bound holds with `ξ_{[k+s,N]}` in place of `ξ_{[0,k]}`."

Lean form: `I_i` is `crossingInfoPast` (and `crossingInfoFuture`), in `[0, ∞]`; the bound is
`ENNReal.ofReal` of the paper's right side. The square integrability of each displacement
`Y_{k+s} - Y_k` under `P_*` is part of the conclusion, so that `E_*[|Y_{k+s} - Y_k|²]`
(`meanSquaredDisplacement`) is not junk. `A(N) = twoEndedGrowthSize … N`. -/
def SampledInterval.partII.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ N a n : ℕ, IsCutRun N a n → ∀ s : ℕ, 4 ≤ s → 16 * s ≤ N →
  ∀ i : ℕ, (s : ℝ) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * twoEndedGrowthSize η d v P ξ N) ≤ N →
    (∀ k ∈ Finset.Ico a (a + n), Integrable (fun p : Ω × Path =>
        ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2) (heightSampledLaw η d v P ξ N)) ∧
    crossingInfoPast η d v P ξ N a n s i ≤ ENNReal.ofReal (C + Real.log (1 +
      ((4 : ℝ) ^ i)⁻¹ * meanSquaredDisplacement η d v P ξ N a n s)) ∧
    crossingInfoFuture η d v P ξ N a n s i ≤ ENNReal.ofReal (C + Real.log (1 +
      ((4 : ℝ) ^ i)⁻¹ * meanSquaredDisplacement η d v P ξ N a n s))

/-- **Lemma 9.6(i)** (Prescribing both ends).

"In the setting of Lemma 9.5(ii): (i) for every integer `4 ≤ s' ≤ s` there is a law `P'`
of `ξ_{[0,s+2s']}` with `KL(P' ‖ P) ≤ I_i` and
`E'[𝔉_{s+2s'}] ≥ γ̄(s+2s') + E_*[|Y_{k+s}-Y_k|²]/(2s) - 2𝖣(s') - 4^{i+1}/s' - C(log N + B_N s/N)`."

Lean form: `P'` is a probability measure on `Ω` (module docstring); `I_i = crossingInfoPast`
(the redraw keeps `k`, `ξ_{[0,k]}` and the two indices, as in the proof of Lemma 9.6); the
integrability of `𝔉_{s+2s'}` under `P'` is part of the conclusion. Parts (i) and (ii) are split. -/
def PrescribedEnds.partI.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ N a n : ℕ, IsCutRun N a n → ∀ s : ℕ, 4 ≤ s → 16 * s ≤ N →
  ∀ i : ℕ, (s : ℝ) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * twoEndedGrowthSize η d v P ξ N) ≤ N →
  ∀ s' : ℕ, 4 ≤ s' → s' ≤ s →
  ∃ P' : Measure Ω, IsProbabilityMeasure P' ∧
    klDiv P' P ≤ crossingInfoPast η d v P ξ N a n s i ∧
    Integrable (twoEndedHeight η d v ξ 0 ((s + 2 * s' : ℕ) : ℝ) 0 0) P' ∧
    velocity η d v P ξ * ((s + 2 * s' : ℕ) : ℝ) +
        meanSquaredDisplacement η d v P ξ N a n s / (2 * s) - 2 * deficit η d v P ξ s' -
        (4 : ℝ) ^ (i + 1) / s' -
        C * (Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * s / N) ≤
      (∫ ω, twoEndedHeight η d v ξ 0 ((s + 2 * s' : ℕ) : ℝ) 0 0 ω ∂P')

/-- **Lemma 9.6(ii)** (Prescribing both ends).

"(ii) if `C₀, b ≥ 1`, `4^i ≤ sb < 4^{i+1}` and `log N + B_N s/N + 𝖣(s) + Â(3s) ≤ C₀b`, then
`E_*[|Y_{k+s} - Y_k|²] ≤ C sb` with `C` depending on `C₀`."

In the setting of Lemma 9.5(ii). Lean form: the square integrability of the displacements is
part of the conclusion, so that the bound is not about Lean's junk value. -/
def PrescribedEnds.partII.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ N a n : ℕ, IsCutRun N a n → ∀ s : ℕ, 4 ≤ s → 16 * s ≤ N →
  ∀ i : ℕ, (s : ℝ) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * twoEndedGrowthSize η d v P ξ N) ≤ N →
  ∀ b : ℝ, 1 ≤ b → (4 : ℝ) ^ i ≤ s * b → (s : ℝ) * b < (4 : ℝ) ^ (i + 1) →
    Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * s / N + deficit η d v P ξ s +
        hatGrowthSize η d v P ξ (3 * s) ≤ C₀ * b →
    (∀ k ∈ Finset.Ico a (a + n), Integrable (fun p : Ω × Path =>
        ‖p.2 ((k + s : ℕ) : ℝ) - p.2 k‖ ^ 2) (heightSampledLaw η d v P ξ N)) ∧
    meanSquaredDisplacement η d v P ξ N a n s ≤ C * s * b

/-- **Lemma 9.7** (Short attachments).

"Let `C₀ ≥ 1` and `θ ∈ (0,1]`. There is `C`, depending on `C₀`, `θ`, `u⋆` and `η`, with the
following property. Let `4 ≤ a ≤ s/4` be integers with `s ≥ C`, and `b ≥ 4` a real with
`θab ≥ 4` and `log s + Â(j) ≤ C₀b` for all integers `4 ≤ j ≤ 3s`. Then there is a law `P'` of
`ξ_{[0,s]}` with `KL(P' ‖ P) ≤ log(s/a) + C`, `E'[𝔉_s] ≥ γ̄s - 2𝖣(a) - θb - C log s`."

Lean form: `P'` is a probability measure on `Ω` (module docstring); the integrability of `𝔉_s`
under `P'` is part of the conclusion. -/
def ShortAttachment.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ a s : ℕ, 4 ≤ a → 4 * a ≤ s → C ≤ s →
  ∀ b : ℝ, 4 ≤ b → 4 ≤ θ * a * b →
    (∀ j : ℕ, 4 ≤ j → j ≤ 3 * s → Real.log s + hatGrowthSize η d v P ξ j ≤ C₀ * b) →
  ∃ P' : Measure Ω, IsProbabilityMeasure P' ∧
    klDiv P' P ≤ ENNReal.ofReal (Real.log ((s : ℝ) / a) + C) ∧
    Integrable (twoEndedHeight η d v ξ 0 s 0 0) P' ∧
    velocity η d v P ξ * s - 2 * deficit η d v P ξ a - θ * b - C * Real.log s ≤
      (∫ ω, twoEndedHeight η d v ξ 0 s 0 0 ω ∂P')

/-- **The bound (9.5)** in the proof of Lemma 9.5. It is an intermediate statement, used in the
proofs of Lemma 9.5, Lemma 9.11 (Step 2), Lemma 9.15 (Step 3) and Proposition 9.17 (Step 1).

"For `m` fixed cuts of `[0, N]` as in Lemma 8.7, let `D` be `𝔉°_{0,N}(0,0)` minus the sum of
the `m+1` heights `𝔉°` at the sampled positions. … Hence `E_*[|D|] ≤ Cm log N`. All pieces are
integrable since (9.3) bounds their positive parts."

Lean form: cuts `0 = r₀ < r₁ < ⋯ < r_{m+1} = N` at mutual distance at least `2` (as in
(9.1)), `N ≥ 64` an integer as in the setting of Lemma 9.5; the pieces are
`𝔉°_{r_j, r_{j+1}}(Y_{r_j}, Y_{r_{j+1}})` (`Y_0 = Y_N = 0` `P_*`-almost surely). The conclusion
states the integrability of every piece and of `D` under `P_*`. -/
def CutDefect.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ N : ℕ, 64 ≤ N → ∀ m : ℕ, ∀ r : Fin (m + 2) → ℝ, r 0 = 0 → r (Fin.last (m + 1)) = N →
    (∀ j : Fin (m + 1), r j.castSucc + 2 ≤ r j.succ) →
    let D : Ω × Path → ℝ := fun p => freeHeight η d v ξ 0 N 0 0 p.1 - (∑ j : Fin (m + 1),
      freeHeight η d v ξ (r j.castSucc) (r j.succ) (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1)
    (∀ j : Fin (m + 1), Integrable (fun p : Ω × Path =>
      freeHeight η d v ξ (r j.castSucc) (r j.succ) (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1)
      (heightSampledLaw η d v P ξ N)) ∧
    Integrable D (heightSampledLaw η d v P ξ N) ∧
    (∫ p, |D p| ∂heightSampledLaw η d v P ξ N) ≤ C * m * Real.log N

end KPZ
