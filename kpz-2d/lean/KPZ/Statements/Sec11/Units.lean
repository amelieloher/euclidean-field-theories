module

public import KPZ.Statements.Sec11.Limit

/-! # Size of the limit and estimates in every time unit -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ

/-- **Proposition 11.3.** The standard deviation
`q(r)` is the limit of `A(rT)/A(T)`, with `q(1)=1` and
`C⁻¹(r/r')^δ ≤ q(r)/q(r') ≤ C(r/r')^c_*` for `r ≥ r' > 0`. In units `r,q(r),√(rq(r))` the pair
is again a strong limit. The origin gain at duration one has an exponential moment and a
positive probability of exceeding or equalling one. The weighted stationary shape has every
finite moment, with weight `(1+|x|)^(-9/10)`.

The ratio convergence is for every witnessing sequence. The conclusion records positivity and
square integrability used by the real standard deviation. Nonnegative moments are lower
integrals and the spatial supremum is extended. -/
def strong_limit_rescale_and_moments.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G : ℝ), 1 ≤ Cw → HasUniformGrowthBounds η Cw δ cStar G →
  ∃ (C c : ℝ) (Cm : ℝ → ℝ), 1 ≤ C ∧ 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    let q := limitSize P (fun ω => (Z ω).1)
    (∀ (r : ℝ) (hr : 0 < r),
      MemLp (fun ω => landscapeValue (Z ω).1 0 r hr 0 0) 2 P ∧
      0 < q r hr ∧
      (∀ S : ℕ → StationaryScale η Cw, StrongLimitAlong P Z S →
        Tendsto (fun n =>
          (S n).toKernelScale.size η (r * (S n).T) / (S n).toKernelScale.size η (S n).T)
          atTop (𝓝 (q r hr))) ∧
      IsStrongLimit η Cw P (fun ω => rescaleLimit r (q r hr) hr (Z ω))) ∧
    q 1 zero_lt_one = 1 ∧
    (∀ (r r' : ℝ) (hr' : 0 < r') (hrr' : r' ≤ r),
      C⁻¹ * (r / r') ^ δ ≤ q r (hr'.trans_le hrr') / q r' hr' ∧
      q r (hr'.trans_le hrr') / q r' hr' ≤ C * (r / r') ^ cStar) ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |landscapeGain (Z ω).1 0 1 zero_lt_one 0 0|)) ∂P) ≤
      ENNReal.ofReal C ∧
    ENNReal.ofReal c ≤ P {ω | 1 ≤ landscapeGain (Z ω).1 0 1 zero_lt_one 0 0} ∧
    ∀ p : ℝ, 1 ≤ p →
      (∫⁻ ω, weightedHeight (fun x => (Z ω).2 (0, x)) ^ p ∂P) ≤ ENNReal.ofReal (Cm p)

/-- **Lemma 11.4.** For every `α > 0`, the absolute
gain supremum on the unit interval with weight `(1+|x|+|y|)^(-α)` exceeds `z ≥ 1` with
probability at most `C exp(-cz)`. The supremum is extended. -/
def strong_limit_weighted_gain_tail.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G α : ℝ), 1 ≤ Cw →
    HasUniformGrowthBounds η Cw δ cStar G → 0 < α →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∀ z ≥ (1 : ℝ),
      P {ω | ENNReal.ofReal z < weightedGain α (landscapeGain (Z ω).1 0 1 zero_lt_one)} ≤
        ENNReal.ofReal (C * Real.exp (-c * z))

/-- **Lemma 11.5.** On an interval of length at most
eight there is `U ≥ 1`, measurable from the restricted two-ended field, with
`P[U>z] ≤ C exp(-z^c)` for `z ≥ 1`, bounding the weighted gain by
`U(t-s)^(δ/2)`. If the positions have norm at most `M`, both durations are at least `1/M`
and the sum `τ` of the four distances is at most one, the value difference is at most
`(UM)^C τ^(δ/6)`.

An order-connected set expresses a time interval. Exact restriction measurability is possible
by taking the dyadic supremum version, with a finite fallback on the restriction-measurable
null set where it is infinite. Both estimates hold on the same full-measure event. -/
def strong_limit_window_bounds.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G α : ℝ), 1 ≤ Cw →
    HasUniformGrowthBounds η Cw δ cStar G → 0 < α → α ≤ δ / (2 + 2 * cStar) →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∀ I : Set ℝ, OrdConnected I → (∀ s ∈ I, ∀ t ∈ I, t - s ≤ 8) →
      ∃ U : Ω → ℝ, Measurable[landscapeSigma (fun ω => (Z ω).1) I] U ∧
        (∀ ω, 1 ≤ U ω) ∧
        (∀ z ≥ (1 : ℝ), P {ω | z < U ω} ≤ ENNReal.ofReal (C * Real.exp (-(z ^ c)))) ∧
        ∀ᵐ ω ∂P,
          (∀ (s t : ℝ) (hst : s < t), s ∈ I → t ∈ I → ∀ x y,
            |landscapeGain (Z ω).1 s t hst x y| ≤
              U ω * (t - s) ^ (δ / 2) * (1 + ‖x‖ + ‖y‖) ^ α) ∧
          ∀ (M s t s' t' : ℝ) (hst : s < t) (hst' : s' < t'),
            1 ≤ M → s ∈ I → t ∈ I → s' ∈ I → t' ∈ I →
            1 / M ≤ t - s → 1 / M ≤ t' - s' →
            ∀ x y x' y' : Plane, ‖x‖ ≤ M → ‖y‖ ≤ M → ‖x'‖ ≤ M → ‖y'‖ ≤ M →
              let τ := |s - s'| + |t - t'| + ‖x - x'‖ + ‖y - y'‖
              τ ≤ 1 →
                |landscapeValue (Z ω).1 s t hst x y -
                  landscapeValue (Z ω).1 s' t' hst' x' y'| ≤
                  (U ω * M) ^ C * τ ^ (δ / 6)

end KPZ
