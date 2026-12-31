module

public import KPZ.Defs.Strong.Units
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window

/-!
# Paper 2, Corollary 5.22: the velocity is negative

Source: `paper-strong/sections/05-lower.tex:841–856` (`c.negative`).

`γ` is `velocity` (`Defs/Sec09a/Setting.lean`): the `limUnder` of `E[G_T]/T`, with
`G_T = twoEndedHeight η d v ξ 0 T 0 0`. Both statements below also assert that `E[G_T]/T`
converges to it, so that `velocity` is the limit of the paper and not a junk value.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.Strong

/-- **Corollary 5.22 of paper 2, window form.** For every `Cw ≥ 1` there are `C, c > 0`, depending
on `Cw` and `η` only, such that for every regular white noise on the plane and every
`(d, v) ∈ 𝔉_±(Cw)`, `E[G_T]/T → γ` and `-C ≤ γ ≤ -c`.

This is the form in which the proof of `c.negative` (`05-lower.tex:847–856`) runs: its inputs
(Lemma 5.2, Corollary 5.21, Proposition 5.1) are stated in Lean for `𝔉_±(Cw)`. It implies the
printed statement (`NegativeVelocity.Stmt`) since in units of `R_*` the parameters lie in
`𝔉_±(max V 1)` (`02-setting.tex:11`). The noise is regular, as in the Lean statements of
Section 5 (Section 9 of the combined paper). -/
def NegativeVelocityWindow.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow Cw d v →
        Tendsto (fun T => meanHeight η d v P ξ T / T) atTop (𝓝 (velocity η d v P ξ)) ∧
        -C ≤ velocity η d v P ξ ∧ velocity η d v P ξ ≤ -c

/-- **Corollary 5.22 of paper 2** (The velocity).

`paper-strong/sections/05-lower.tex:841–843`: "There is `c > 0`, depending only on `V` and `ρ`,
such that `-C ≤ γ ≤ -c` for all `0 < v ≤ V`."

Here `γ = lim_{T→∞} T⁻¹ E[G_T]` (`01-introduction.tex:126`, (e.mean)), in units of `R_*`: cutoff
`e^{-2π/v}`, on the plane. Lean form: `ρ = η ∗ η` is given by `η`; the constants `C, c` are
chosen before the noise and `v`; `γ` is computed for an arbitrary white noise on an arbitrary
probability space (it does not depend on them); the existence of the limit is part of the
conclusion. -/
def NegativeVelocity.Stmt : Prop :=
  ∀ η : Mollifier, ∀ V : ℝ, 0 < V →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
      ∀ v : ℝ, 0 < v → v ≤ V →
        Tendsto (fun T => meanHeight η (starCutoff v) v P ξ T / T) atTop
          (𝓝 (velocity η (starCutoff v) v P ξ)) ∧
        -C ≤ velocity η (starCutoff v) v P ξ ∧ velocity η (starCutoff v) v P ξ ≤ -c

end KPZ.Strong
