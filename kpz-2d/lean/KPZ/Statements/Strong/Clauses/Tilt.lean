module

public import KPZ.Statements.Sec09b.Tilt

/-!
# Paper 2, Lemma 6.2: one interval seen from the others, with the bound on `log Ξ_j`

Source: `paper-strong/sections/06-upper.tex:127–134` (`l.tilt`); `Ξ_j` is defined at `:122`, the
split (e.upper.split) at `:123–126`, and the proof of the new bound ("The ratio") at `:142`.

Draft-4 Lemma 9.20 (`IntervalTilt`) bounds `‖∂_j𝔉_t − ∂_jV_j‖_p`, that is `‖∂_j log Ξ_j‖_p`. Paper 2
bounds `‖log Ξ_j‖_p` itself. This file states that bound, and Lemma 6.2 as the conjunction.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- `log Ξ_j` for the interval `[a, b] = [js, (j+1)s]` of `[0, t]`: the logarithm of the ratio of
the kernel `K_{0,t}(0,0)` to the kernel with the noise switched off on `[r−1, r+1]` at each end
`r ∈ (0,t)` of `[a, b]`.

`paper-strong/sections/06-upper.tex:122`: "Let `Ξ_j` be the ratio of `K_{0,t}(0,0)` to the kernel
displayed above." The numerator is `e^{𝔉_t}` with `𝔉_t = twoEndedHeight 0 t 0 0`; the denominator is
the mass of the bridge `P^{0,0}_{0,t}` with the active set `endsRemovedSet t a b`, the noise on
`[1, t−1]` minus the two removed intervals. Both carry the same free factor, which cancels in the
ratio. (`𝔉_t` is almost surely the logarithm of the mass with the active set `[1, t−1]`,
`Rough.height_ae_eq_log_mass`.) -/
def removalLogRatio (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (t a b : ℝ) (ω : Ω) : ℝ :=
  twoEndedHeight η d v ξ 0 t 0 0 ω -
    Real.log (mass η d v ξ (endsRemovedSet t a b) 0 t
      (Kernel.const Ω (Measure.dirac (0, 0))) ω).toReal

/-- **Lemma 6.2 of paper 2**, the bound on the ratio: "`‖log Ξ_j‖_p ≤ C(p)` for every `j < n`"
(`paper-strong/sections/06-upper.tex:127–134`), for real `s ≥ 4`, integers `n ≥ 1`, `t = ns` and
`1 ≤ p < ∞`.

Lean form: `log Ξ_j` is `removalLogRatio … (ns) (js) ((j+1)s)`; `C(p)` is a function `Cp` chosen
before the probability space; the norm is `eLpNorm` and `log Ξ_j ∈ L^p` is stated. The parameters
are in the one-sided window `𝔉(C₀)` (`Window`), the condition (e.window.one) under which Lemma 4.4
(`l.removal`) applies (`04-products.tex:13`, `:405`); this contains `𝔉_±(C₀)` of
`IntervalTilt`. The noise is a regular white noise, as in `IntervalTilt`. -/
def IntervalTiltRatio.Stmt : Prop :=
  ∀ η : Mollifier, ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∃ Cp : ℝ → ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, Window C₀ d v →
      ∀ s : ℝ, 4 ≤ s → ∀ n j : ℕ, j < n → ∀ p : ℝ, 1 ≤ p →
        let X := removalLogRatio η d v ξ (n * s) (j * s) ((j + 1) * s)
        MemLp X (ENNReal.ofReal p) P ∧ eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cp p)

/-- **Lemma 6.2 of paper 2** (One interval seen from the others), all its clauses:
`paper-strong/sections/06-upper.tex:127–134`: "Let `s ≥ 4` be real, `n ≥ 1` an integer, `t = ns`,
`1 ≤ p < ∞` and `z ≥ 0`. Then `‖log Ξ_j‖_p ≤ C(p)` for every `j < n`, and
`(1/n) ∑_{j<n} P̄^j_*[G_{js,(j+1)s}(Y_{js}, Y_{(j+1)s}) > γs + zA(s)] ≤ Ce^{-cz}`,
`(1/n) ∑_{j<n} P̄^j_*[sup_{r ∈ I_j} |Y_r − Y_{js}| > z𝔯(s)] ≤ C(1+z)^{-1/2}`,
`(1/n) ∑_{j<n} E[|V_j|^p] ≤ C(p)A(s)^p`."

Lean form: the bound on `log Ξ_j` is `IntervalTiltRatio.Stmt`; the three displays are those of
Lemma 9.20 of the combined paper (`IntervalTilt.Stmt`, see its docstring), which also keeps that paper's bound
`‖∂_j𝔉_t − ∂_jV_j‖_p ≤ C(p)` (a consequence, since `∂_j𝔉_t − ∂_jV_j = ∂_j log Ξ_j` and `∂_j` has
norm at most two on `L^p`). -/
def IntervalTiltPaper.Stmt : Prop :=
  IntervalTiltRatio.Stmt ∧ IntervalTilt.Stmt

end KPZ.Strong
