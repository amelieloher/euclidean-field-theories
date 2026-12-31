module

public import KPZ.Defs.Sec09b.OneInterval

/-!
# Paper 2, Lemma 6.4: the price of a gradual translation

Source: `paper-strong/sections/06-upper.tex:225–230` (`l.gradual`); the translation `T_φ` is defined
at `:183–187`, the ramp `φ` at `:210–216`. In the combined paper this is a step of the proof of Lemma 9.24; the
Lean has it as `KPZ.Grouping.gradual_height_bound` (`Proofs/Sec09b/Grouping/Height.lean`).

The two definitions below restate, in the statement layer, the definitions `KPZ.Grouping.gradual`
and `KPZ.Grouping.translate` of the proof files (they agree by `rfl`).
-/

@[expose] public noncomputable section

open MeasureTheory

namespace KPZ.Strong

/-- The gradual translation `φ` on a group `[u, w] = [t_-, t_+]` around an interval
`[a, b] = I_j` (`06-upper.tex:210–216`): `0` before `u`, linear from `0` to `x` on `[u, a]`, equal
to `x` on `[a, b]`, linear from `x` to `0` on `[b, w]`, and `0` after `w`. -/
def gradualRamp (u a b w : ℝ) (x : Plane) : Path :=
  ⟨fun r => ((min a r - min u r) / (a - u) - (min w r - min b r) / (w - b)) • x, by fun_prop⟩

/-- The noise moved by `φ(r)` at the time `r`: `(T_φ ξ)(r, y) = ξ(r, y - φ(r))`
(`06-upper.tex:185`). As a random linear functional, `(T_φ ξ)(h) = ξ(h(·, · + φ(·)))`. -/
def translateNoise {Ω : Type} (φ : ℝ → Plane) (ξ : NoiseSpace ⊤ → Ω → ℝ) :
    NoiseSpace ⊤ → Ω → ℝ :=
  mapNoise (l' := ⊤) (spaceTimeShift ⊤ 0 φ) 1 ξ

/-- **Lemma 6.4 of paper 2** (The price of a gradual translation).

`paper-strong/sections/06-upper.tex:225–230`: "Let `J`, `j`, `x`, `[t_-, t_+]` and `φ` be as above,
let `h = min{js - t_-, t_+ - (j+1)s}`, and let `Y` be the path of `H_{0,t}(0,0)`. Then
`E[(G_t - T_φ G_t)²] ≤ 4|x|⁴/h² + (36|x|²/h²) E_*[sup_{t_- ≤ r ≤ t_+} |Y_r - Y_{t_-}|²]`."

Lean form.
* The group `[t_-, t_+] = [u, w]` and the interval `I_j = [js, (j+1)s] = [a, b]` are any reals
  with `0 ≤ u < a ≤ b < w ≤ t` and `t ≥ 2` (the paper's are of this kind); `φ = gradualRamp u a b w x`
  and `h = min(a - u, w - b)`.
* `G_t = G_{0,t}(0,0)` is `twoEndedHeight η d v ξ 0 t 0 0` (the logarithm of the two-ended mass,
  that is the gain `H_{0,t}(0,0) - log p_t(0)`), and `T_φ G_t` is the same function of `T_φ ξ`.
* `E_*` is the joint law of the noise and the sampled path `Y` of `H_{0,t}(0,0)`
  (`heightSampledLaw`, the measure `P_*` of `06-upper.tex`).
* Since the Lean expectation is a Bochner integral, the hypothesis that
  `sup_{u ≤ r ≤ w} |Y_r - Y_u|²` is integrable under `P_*` encodes the case where the right side
  is finite (otherwise the printed bound is empty), and the conclusion includes the integrability
  of `(G_t - T_φ G_t)²`.
* The parameters are any `d > 0`, `v ≥ 0`, with a regular white noise on the plane: no window
  is needed (paper 2: `0 < v ≤ V`, `d = e^{-2π/v}`). -/
def GradualTranslation.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 ≤ v →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (t u a b w : ℝ), 2 ≤ t → 0 ≤ u → u < a → a ≤ b → b < w → w ≤ t → ∀ x : Plane,
    let h := min (a - u) (w - b)
    let G := twoEndedHeight η d v ξ 0 t 0 0
    let Gφ := twoEndedHeight η d v (translateNoise (gradualRamp u a b w x) ξ) 0 t 0 0
    let D := fun Y : Path => ⨆ r : Set.Icc u w, ‖Y r - Y u‖
    Integrable (fun p => D p.2 ^ 2) (heightSampledLaw η d v P ξ t) →
      Integrable (fun ω => (G ω - Gφ ω) ^ 2) P ∧
      ∫ ω, (G ω - Gφ ω) ^ 2 ∂P ≤
        4 * ‖x‖ ^ 4 / h ^ 2 +
          36 * ‖x‖ ^ 2 / h ^ 2 * ∫ p, D p.2 ^ 2 ∂heightSampledLaw η d v P ξ t

end KPZ.Strong
