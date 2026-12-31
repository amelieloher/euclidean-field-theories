module

public import KPZ.Defs.Products
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Bases
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded

/-!
# Steps of the proof of Corollary 7.3 of paper 2

Measure-theoretic steps, independent of the kernels:
* `quot_le_add`: on the event where the two gains are `ε`-close, the quotient of the plane is at
  most that of the torus plus `ε` (weights `(1+|x|+|y|)^α ≥ 1`);
* `lintegral_min_rpow_le`: the truncated `p`-th moment of a maximum that is dominated, off a bad
  event, by `X + ε`, where `‖X‖_p ≤ B`;
* `lintegral_heights_congr`: integrals of functions of finitely many two-ended heights are the same
  for any two white noises on the plane (`Foundations.TwoEndedLaw`);
* `iSup_eq_iSup_denseRange`: the supremum of a continuous function is its supremum over a dense
  sequence.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Strong

/-- If `|g - g'| < ε` and `w ≥ 1`, then `|g - c|/w ≤ |g' - c|/w + ε`, in `ℝ≥0∞`. -/
public theorem quot_le_add {g g' c w ε : ℝ} (hw : 1 ≤ w) (h : |g - g'| < ε) :
    ENNReal.ofReal (|g - c| / w) ≤ ENNReal.ofReal (|g' - c| / w) + ENNReal.ofReal ε := by
  have hw0 : 0 < w := by linarith
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le)
  have h1 : |g - c| ≤ |g' - c| + |g - g'| := by
    calc |g - c| = |(g' - c) + (g - g')| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h2 : |g - g'| / w ≤ |g - g'| := div_le_self (abs_nonneg _) hw
  calc |g - c| / w ≤ (|g' - c| + |g - g'|) / w := by gcongr
    _ = |g' - c| / w + |g - g'| / w := add_div _ _ _
    _ ≤ |g' - c| / w + ε := by linarith

/-- Minkowski with a constant: `∫ (X + c)^p ≤ ((∫ X^p)^{1/p} + c)^p` for a probability measure. -/
public theorem lintegral_add_const_rpow_le {W : Type} [MeasurableSpace W] {Q : Measure W}
    [IsProbabilityMeasure Q] {X : W → ℝ≥0∞} (hX : AEMeasurable X Q) (c : ℝ≥0∞) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫⁻ ω, (X ω + c) ^ p ∂Q ≤ ((∫⁻ ω, X ω ^ p ∂Q) ^ (1 / p) + c) ^ p := by
  have hp0 : 0 < p := by linarith
  have h := ENNReal.lintegral_Lp_add_le (μ := Q) hX (aemeasurable_const (b := c)) hp
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one] at h
  have h' := ENNReal.rpow_le_rpow h hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h'
  exact h'

/-- The truncated `p`-th moment of a maximum `Y = max_i Y_i` that is at most `X + ε` off a bad
event: `∫ min(Y, M)^p ≤ (‖X‖_p + ε)^p + M^p Q(Bad)`. -/
public theorem lintegral_min_rpow_le {W : Type} [MeasurableSpace W] {Q : Measure W}
    [IsProbabilityMeasure Q] {N : ℕ} {Y : Fin N → W → ℝ≥0∞} {X : W → ℝ≥0∞}
    (hX : AEMeasurable X Q) {Bad : Set W} (hBad : MeasurableSet Bad) {ε M : ℝ≥0∞} {p : ℝ}
    (hp : 1 ≤ p) (hY : ∀ ω ∉ Bad, ∀ i, Y i ω ≤ X ω + ε) :
    ∫⁻ ω, (min (⨆ i, Y i ω) M) ^ p ∂Q ≤
      ((∫⁻ ω, X ω ^ p ∂Q) ^ (1 / p) + ε) ^ p + M ^ p * Q Bad := by
  have hp0 : 0 ≤ p := by linarith
  have hpt : ∀ ω, (min (⨆ i, Y i ω) M) ^ p ≤ (X ω + ε) ^ p + M ^ p * Bad.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ Bad
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      exact (ENNReal.rpow_le_rpow (min_le_right _ _) hp0).trans le_add_self
    · refine (ENNReal.rpow_le_rpow ((min_le_left _ _).trans (iSup_le (hY ω hω))) hp0).trans
        le_self_add
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ ((measurable_one.indicator hBad).const_mul _),
    lintegral_const_mul _ (measurable_one.indicator hBad), lintegral_indicator_one hBad]
  gcongr
  exact lintegral_add_const_rpow_le hX ε hp

/-- Integrals of a measurable function of finitely many two-ended heights are the same for any two
white noises on the plane. -/
public theorem lintegral_heights_congr {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace ⊤ → Ω' → ℝ} (hξ' : IsWhiteNoise ⊤ ξ' P') {s t : ℝ} (hst : s + 2 ≤ t)
    {N : ℕ} (z : Fin N → Plane × Plane) {Φ : (Fin N → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun i => twoEndedHeight η d v ξ s t (z i).1 (z i).2 ω) ∂P =
      ∫⁻ ω, Φ (fun i => twoEndedHeight η d v ξ' s t (z i).1 (z i).2 ω) ∂P' := by
  have hlaw := Foundations.twoEndedLaw η d v ⊤ hd hv le_top Ω P ξ hξ Ω' P' ξ' hξ' N
    (fun _ => s) (fun _ => t) (fun i => (z i).1) (fun i => (z i).2) (fun _ => hst)
  have hm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
      Measurable fun ω (i : Fin N) => twoEndedHeight η d v ξ s t (z i).1 (z i).2 ω :=
    Measurable.of_eval fun i =>
      (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2.1 _ _
  rw [← lintegral_map hΦ (hm hξ), hlaw, lintegral_map hΦ (hm hξ')]

/-- The supremum of a continuous function into `ℝ≥0∞` is its supremum over a dense sequence. -/
public theorem iSup_eq_iSup_denseRange {Z : Type*} [TopologicalSpace Z] {u : ℕ → Z}
    (hu : DenseRange u) {f : Z → ℝ≥0∞} (hf : Continuous f) : ⨆ z, f z = ⨆ n, f (u n) := by
  refine le_antisymm (iSup_le fun z => ?_) (iSup_le fun n => le_iSup f (u n))
  exact hu.induction_on (p := fun z => f z ≤ ⨆ n, f (u n)) z
    (isClosed_le hf continuous_const) (fun n => le_iSup (fun n => f (u n)) n)

/-- A supremum of finite reals is the increasing limit of the truncated finite maxima:
`⨆ n, a n = ⨆ N, min (max_{i < N} a i) N` when every `a n < ∞`. -/
public theorem iSup_eq_iSup_min_fin {a : ℕ → ℝ≥0∞} (ha : ∀ n, a n ≠ ⊤) :
    ⨆ n, a n = ⨆ N : ℕ, min (⨆ i : Fin N, a i) (N : ℝ≥0∞) := by
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun N => ?_)
  · obtain ⟨K, hK⟩ := exists_nat_ge (a n).toReal
    let N := max (n + 1) K
    refine le_trans ?_ (le_iSup (fun N : ℕ => min (⨆ i : Fin N, a i) (N : ℝ≥0∞)) N)
    refine le_min (le_iSup_of_le (⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)⟩ :
      Fin N) le_rfl) ?_
    have hKN : ((K : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    calc a n = ENNReal.ofReal (a n).toReal := (ENNReal.ofReal_toReal (ha n)).symm
      _ ≤ ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_le_ofReal (hK.trans hKN)
      _ = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
  · exact (min_le_left _ _).trans (iSup_le fun i => le_iSup a i)

end KPZ.Strong
