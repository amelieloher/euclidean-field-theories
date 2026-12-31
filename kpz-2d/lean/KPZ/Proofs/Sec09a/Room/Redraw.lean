module

public import KPZ.Proofs.Sec09a.Room.Median
public import KPZ.Statements.Sec09a.Information
import KPZ.Proofs.Sec09a.Room.Entropy
import KPZ.Proofs.Foundations.Information.Redraw

/-!
# Concentration under the actual neighbour law

The fixed-cut form of the redraw argument in
Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem profile_redraw_tail {B C : Type} [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure B} {ν : Measure C} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : B × C → ℝ} (hW : Measurable W) {k : ℝ}
    (ht : ∀ z : ℝ, 0 ≤ z → ∀ᵐ a ∂μ,
      ν.real {c | z < W (a, c)} ≤ 2 * Real.exp (-(k * min (z ^ 2) z))) :
    ∀ z : ℝ, 0 ≤ z →
      (μ.prod ν).real {q | z < W q} ≤ 2 * Real.exp (-(k * min (z ^ 2) z)) := by
  intro z hz
  let R := 2 * Real.exp (-(k * min (z ^ 2) z))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  change (μ.prod ν).real {q | z < W q} ≤ R
  rw [← ENNReal.toReal_ofReal hR, measureReal_def]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [Measure.prod_apply (measurableSet_lt measurable_const hW)]
  refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  filter_upwards [ht z hz] with a ha
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) hR).mpr ha

/-- For an exterior observation and a discrete position index, redraw the
neighbour independently. The conditional tail in the redraw gives an
integrable deviation and its first-moment bound under the actual joint law. -/
public theorem profile_redraw_bound {Ω X G A : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    [MeasurableSpace G] [MeasurableSpace A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {idx : Ω → X} {past : Ω → G} {neighbour : Ω → A}
    (hi : Measurable idx) (hg : Measurable past) (ha : Measurable neighbour)
    (hind : IndepFun past neighbour μ)
    (hinfo : condMutualInfo μ idx (MeasurableSpace.comap neighbour inferInstance)
      (MeasurableSpace.comap past inferInstance) ≠ ⊤)
    {F : (G × X) × A → ℝ} (hF : Measurable F) {b k δ : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (ht : ∀ z : ℝ, 0 ≤ z → ∀ᵐ p ∂(μ.map fun ω => (past ω, idx ω)),
      (μ.map neighbour).real {ω | z * b <
        |F (p, ω) - lowerMedian (μ.map neighbour) (fun u => F (p, u))|} ≤
        2 * Real.exp (-(k * min (z ^ 2) z))) :
    let D : Ω → ℝ := fun ω =>
      |F ((past ω, idx ω), neighbour ω) -
        lowerMedian (μ.map neighbour) (fun u => F ((past ω, idx ω), u))|
    Integrable D μ ∧ (∫ ω, D ω ∂μ) ≤ b * (δ +
      ((condMutualInfo μ idx (MeasurableSpace.comap neighbour inferInstance)
        (MeasurableSpace.comap past inferInstance)).toReal + Real.log 3) / (k / 2 * δ)) := by
  let T (ω : Ω) := ((past ω, idx ω), neighbour ω)
  let μ' := μ.map T
  let ν := μ.map neighbour
  let ρ := μ.map fun ω => (past ω, idx ω)
  let Q := ρ.prod ν
  let m (p : G × X) := lowerMedian ν fun u => F (p, u)
  have hT : Measurable T := (hg.prodMk hi).prodMk ha
  let : IsProbabilityMeasure μ' := inferInstanceAs (IsProbabilityMeasure (μ.map T))
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map neighbour))
  let : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (μ.map fun ω => (past ω, idx ω)))
  let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (ρ.prod ν))
  have hKL : klDiv μ' Q =
      condMutualInfo μ idx (MeasurableSpace.comap neighbour inferInstance)
        (MeasurableSpace.comap past inferInstance) :=
    (condMutualInfoRedraw Ω μ X A G idx neighbour past hi ha hg hind).symm
  let W : (G × X) × A → ℝ := fun q => |F q - m q.1| / b
  have hm : Measurable m := measurable_lowerMedian ν hF
  have hW : Measurable W := (continuous_abs.measurable.comp (hF.sub (hm.comp measurable_fst))).div_const b
  have hW₀ (q) : 0 ≤ W q := div_nonneg (abs_nonneg _) hb.le
  have htail : ∀ z : ℝ, 0 ≤ z → ∀ᵐ a ∂ρ,
      ν.real {c | z < W (a, c)} ≤ 2 * Real.exp (-(k * min (z ^ 2) z)) := by
    intro z hz
    filter_upwards [ht z hz] with a ha
    have he : {c | z < W (a, c)} = {c | z * b < |F (a, c) - m a|} := by
      ext c
      change z < |F (a, c) - m a| / b ↔ _
      exact lt_div_iff₀ hb
    rw [he]
    exact ha
  obtain ⟨hint, hmean⟩ := profile_entropy_bound μ' Q (hKL ▸ hinfo) hW hW₀ hk hδ hδ₁
    (profile_redraw_tail hW htail)
  have hDi : Integrable (fun ω => b * W (T ω)) μ :=
    ((integrable_map_measure hW.aestronglyMeasurable hT.aemeasurable).mp hint).const_mul b
  have he (ω : Ω) : b * W (T ω) = |F ((past ω, idx ω), neighbour ω) -
        lowerMedian (μ.map neighbour) (fun u => F ((past ω, idx ω), u))| := by
    dsimp only [W, T, m, ν]
    field_simp
  simp_rw [he] at hDi
  refine ⟨hDi, ?_⟩
  simp_rw [← he]
  rw [integral_const_mul, ← integral_map hT.aemeasurable hW.aestronglyMeasurable, ← hKL]
  exact mul_le_mul_of_nonneg_left hmean hb.le

end KPZ.Room
