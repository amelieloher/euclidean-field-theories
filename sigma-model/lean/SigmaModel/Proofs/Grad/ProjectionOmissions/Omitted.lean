module

public import SigmaModel.Proofs.Grad.ProjectionOmissions.Derivative
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools

/-!
# Integration over an omitted output law (P2:L3583–3589)

The history draw over the omitted coarse law is the omitted joint law. A bound at the endpoint by
a test of the restored fine spins and a removal term is integrated with the gain of the omitted
fine law for the first and the removal cost for the second.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.GradProjectionOmissions

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  (h : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (t : Tests)
  (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)

variable (hw : Measurable (Function.uncurry (h.weights ∅).weight))
  [SFinite (h.weights ∅).reference]

include hw

/-- The retained reverse law as an iterated integral. -/
theorem lintegral_reverse (V : Config g.Y n)
    {F : State g.X g.Y n × h.Collection → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂g.reverseJoint φ t h.b U S (h.weights ∅) V =
      ∫⁻ q, ∫⁻ γ, F ((q, V), γ) ∂h.π ∅ (q, V)
        ∂g.conditionalFine φ t h.b U S (h.Z ∅) V := by
  have hκ : Measurable (fun q : Config g.X n => (h.weights ∅).joint (q, V)) :=
    (HistoryObservationKernel.measurable_joint (h.weights ∅) hw).comp measurable_prodMk_right
  rw [Grid.reverseJoint, Measure.lintegral_bind hκ.aemeasurable hF.aemeasurable]
  refine lintegral_congr fun q => ?_
  exact lintegral_map hF measurable_prodMk_left

/-- **Integration of the block bound over an omitted law** (P2:L3583–3589). `ν` is the
omitted coarse law, `ω` the omitted joint law, `μ` the incoming compact law and `e` the gain
of the omission. -/
theorem lintegral_omitted
    {V₀ : Config g.Y n → Prop} (ν : Measure (Config g.Y n))
    (ω : Measure (State g.X g.Y n × h.Collection)) (μ : Measure (Config g.X n))
    (hν : ∀ᵐ V ∂ν, V₀ V)
    (haem : AEMeasurable (g.reverseJoint φ t h.b U S (h.weights ∅)) ν)
    (hbind : ν.bind (g.reverseJoint φ t h.b U S (h.weights ∅)) = ω)
    (hmap : Measurable fun z : State g.X g.Y n × h.Collection =>
      (Collection.undo z.2 z.1).1)
    {e c₁ c₂ : ℝ≥0∞}
    (hgain : ω.map (fun z => (Collection.undo z.2 z.1).1) ≤ e • μ)
    (hlaw : ∀ V, V₀ V → ∀ q ∈ chart t.τ, IsProbabilityMeasure (h.π ∅ (q, V)))
    (hsupp : ∀ V, V₀ V → ∀ᵐ q ∂g.conditionalFine φ t h.b U S (h.Z ∅) V, q ∈ chart t.τ)
    (G : State g.X g.Y n → ℝ≥0∞) {F : Config g.X n → ℝ≥0∞} (hF : Measurable F)
    {H : State g.X g.Y n → ℝ≥0∞} (hH : Measurable H)
    (hG : ∀ V, V₀ V → ∀ q ∈ chart t.τ,
      G (q, V) ≤ c₁ * ∫⁻ γ, F (Collection.undo γ (q, V)).1 ∂h.π ∅ (q, V) + c₂ * H (q, V))
    {s : ℝ≥0∞} (hs : ∫⁻ V, ∫⁻ q, H (q, V) ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν ≤ s) :
    ∫⁻ V, ∫⁻ q, G (q, V) ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν ≤
      c₁ * (e * ∫⁻ x, F x ∂μ) + c₂ * s := by
  set κ := g.reverseJoint φ t h.b U S (h.weights ∅) with hκ
  have hF' : Measurable fun z : State g.X g.Y n × h.Collection =>
      F (Collection.undo z.2 z.1).1 := hF.comp hmap
  have hH' : Measurable fun z : State g.X g.Y n × h.Collection => H z.1 := hH.comp measurable_fst
  have htot : Measurable fun z : State g.X g.Y n × h.Collection =>
      c₁ * F (Collection.undo z.2 z.1).1 + c₂ * H z.1 :=
    (hF'.const_mul _).add (hH'.const_mul _)
  have hbind' (K : State g.X g.Y n × h.Collection → ℝ≥0∞) (hK : Measurable K) :
      ∫⁻ V, ∫⁻ z, K z ∂κ V ∂ν = ∫⁻ z, K z ∂ω := by
    rw [← hbind, Measure.lintegral_bind haem hK.aemeasurable]
  have h1 : ∫⁻ V, ∫⁻ q, G (q, V) ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν ≤
      ∫⁻ z, (c₁ * F (Collection.undo z.2 z.1).1 + c₂ * H z.1) ∂ω := by
    rw [← hbind' _ htot]
    refine lintegral_mono_ae (hν.mono fun V hV => ?_)
    rw [hκ, lintegral_reverse h φ t U S hw V htot]
    refine lintegral_mono_ae ((hsupp V hV).mono fun q hq => ?_)
    have := hlaw V hV q hq
    have hm : Measurable fun γ : h.Collection => F (Collection.undo γ (q, V)).1 :=
      hF'.comp measurable_prodMk_left
    rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm]
    simp only [lintegral_const, measure_univ, mul_one]
    exact hG V hV q hq
  have h2 : ∫⁻ z, H z.1 ∂ω ≤ s := by
    rw [← hbind' _ hH']
    refine le_trans (lintegral_mono_ae (hν.mono fun V hV => ?_)) hs
    rw [hκ, lintegral_reverse h φ t U S hw V hH']
    refine lintegral_mono_ae ((hsupp V hV).mono fun q hq => ?_)
    have := hlaw V hV q hq
    simp only [lintegral_const, measure_univ, mul_one, le_refl]
  have h3 : ∫⁻ z, F (Collection.undo z.2 z.1).1 ∂ω ≤ e * ∫⁻ x, F x ∂μ := by
    rw [← lintegral_map hF hmap]
    exact (lintegral_mono' hgain le_rfl).trans_eq (lintegral_smul_measure _ _)
  refine h1.trans ?_
  rw [lintegral_add_left (hF'.const_mul _), lintegral_const_mul _ hF',
    lintegral_const_mul _ hH']
  exact add_le_add (mul_le_mul_right h3 _) (mul_le_mul_right h2 _)

/-- The removal term integrates to at most its integral under the omitted law, if it is bounded
on the residual support. -/
theorem lintegral_removal_le
    {V₀ : Config g.Y n → Prop} (ν : Measure (Config g.Y n)) [IsFiniteMeasure ν]
    (hν : ∀ᵐ V ∂ν, V₀ V)
    (haem : AEMeasurable (g.reverseJoint φ t h.b U S (h.weights ∅)) ν)
    (hlaw : ∀ V, V₀ V → ∀ q ∈ chart t.τ, IsProbabilityMeasure (h.π ∅ (q, V)))
    (hsupp : ∀ V, V₀ V → ∀ᵐ q ∂g.conditionalFine φ t h.b U S (h.Z ∅) V, q ∈ chart t.τ)
    (hprob : ∀ V, V₀ V → IsProbabilityMeasure (g.conditionalFine φ t h.b U S (h.Z ∅) V))
    (H : State g.X g.Y n → ℝ) (hH : Measurable H) (hH0 : ∀ r, 0 ≤ H r) (K : ℝ)
    (hK : ∀ V, V₀ V → ∀ᵐ q ∂g.conditionalFine φ t h.b U S (h.Z ∅) V, H (q, V) ≤ K)
    {s : ℝ} (hs : ∫ V, ∫ q, H (q, V) ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν ≤ s) :
    ∫⁻ V, ∫⁻ q, ENNReal.ofReal (H (q, V))
      ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν ≤ ENNReal.ofReal s := by
  set π := g.conditionalFine φ t h.b U S (h.Z ∅) with hπ
  set R : Config g.Y n → ℝ := fun V => ∫ q, H (q, V) ∂π V with hR
  have hHV (V : Config g.Y n) : Measurable fun q : Config g.X n => H (q, V) :=
    hH.comp measurable_prodMk_right
  have hfin : ∀ V, V₀ V → ∫⁻ q, ENNReal.ofReal (H (q, V)) ∂π V ≤ ENNReal.ofReal K := by
    intro V hV
    have := hprob V hV
    refine (lintegral_mono_ae ((hK V hV).mono fun q hq => ENNReal.ofReal_le_ofReal hq)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hRl : ∀ V, R V = (∫⁻ q, ENNReal.ofReal (H (q, V)) ∂π V).toReal := fun V =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun q => hH0 _)
      (hHV V).aestronglyMeasurable
  have hRo : ∀ V, V₀ V → ∫⁻ q, ENNReal.ofReal (H (q, V)) ∂π V = ENNReal.ofReal (R V) := by
    intro V hV
    rw [hRl, ENNReal.ofReal_toReal ((hfin V hV).trans_lt ENNReal.ofReal_lt_top).ne]
  have hm : Measurable fun z : State g.X g.Y n × h.Collection => ENNReal.ofReal (H z.1) :=
    (hH.comp measurable_fst).ennreal_ofReal
  have hRm : AEMeasurable R ν := by
    refine ((Measure.measurable_lintegral hm).comp_aemeasurable haem).ennreal_toReal.congr
      (hν.mono fun V hV => ?_)
    rw [hRl]
    refine congrArg ENNReal.toReal ?_
    rw [Function.comp_apply, lintegral_reverse h φ t U S hw V hm]
    refine lintegral_congr_ae ((hsupp V hV).mono fun q hq => ?_)
    have := hlaw V hV q hq
    simp only [lintegral_const, measure_univ, mul_one]
  have hR0 : ∀ V, 0 ≤ R V := fun V => integral_nonneg fun q => hH0 _
  have hRi : Integrable R ν := by
    refine Integrable.of_bound hRm.aestronglyMeasurable (max K 0) (hν.mono fun V hV => ?_)
    rw [Real.norm_of_nonneg (hR0 V), hRl]
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ((hfin V hV).trans ?_)
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  rw [lintegral_congr_ae (hν.mono fun V hV => hRo V hV),
    ← ofReal_integral_eq_lintegral_ofReal hRi (Filter.Eventually.of_forall hR0)]
  exact ENNReal.ofReal_le_ofReal hs

/-- The residual average of a measurable test is measurable along an omitted law. -/
theorem aemeasurable_lintegral_cond
    {V₀ : Config g.Y n → Prop} (ν : Measure (Config g.Y n))
    (hν : ∀ᵐ V ∂ν, V₀ V)
    (haem : AEMeasurable (g.reverseJoint φ t h.b U S (h.weights ∅)) ν)
    (hlaw : ∀ V, V₀ V → ∀ q ∈ chart t.τ, IsProbabilityMeasure (h.π ∅ (q, V)))
    (hsupp : ∀ V, V₀ V → ∀ᵐ q ∂g.conditionalFine φ t h.b U S (h.Z ∅) V, q ∈ chart t.τ)
    {G : State g.X g.Y n → ℝ≥0∞} (hG : Measurable G) :
    AEMeasurable (fun V => ∫⁻ q, G (q, V) ∂g.conditionalFine φ t h.b U S (h.Z ∅) V) ν := by
  have hm : Measurable fun z : State g.X g.Y n × h.Collection => G z.1 := hG.comp measurable_fst
  refine ((Measure.measurable_lintegral hm).comp_aemeasurable haem).congr (hν.mono fun V hV => ?_)
  rw [Function.comp_apply, lintegral_reverse h φ t U S hw V hm]
  refine lintegral_congr_ae ((hsupp V hV).mono fun q hq => ?_)
  have := hlaw V hV q hq
  simp only [lintegral_const, measure_univ, mul_one]

/-- **The block bound integrated over an omitted law**, in real form (P2:L3583–3589): the
restored fine law carries the gain `e`, and the removal term is bounded by `s`. -/
theorem lintegral_block_le
    {V₀ : Config g.Y n → Prop} (ν : Measure (Config g.Y n)) [IsFiniteMeasure ν]
    (ω : Measure (State g.X g.Y n × h.Collection)) (μ : Measure (Config g.X n))
    (hν : ∀ᵐ V ∂ν, V₀ V)
    (haem : AEMeasurable (g.reverseJoint φ t h.b U S (h.weights ∅)) ν)
    (hbind : ν.bind (g.reverseJoint φ t h.b U S (h.weights ∅)) = ω)
    (hmap : Measurable fun z : State g.X g.Y n × h.Collection =>
      (Collection.undo z.2 z.1).1)
    {e c₁ c₂ : ℝ} (he : 0 ≤ e) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hgain : ω.map (fun z => (Collection.undo z.2 z.1).1) ≤ ENNReal.ofReal e • μ)
    (hlaw : ∀ V, V₀ V → ∀ q ∈ chart t.τ, IsProbabilityMeasure (h.π ∅ (q, V)))
    (hsupp : ∀ V, V₀ V → ∀ᵐ q ∂g.conditionalFine φ t h.b U S (h.Z ∅) V, q ∈ chart t.τ)
    (hprob : ∀ V, V₀ V → IsProbabilityMeasure (g.conditionalFine φ t h.b U S (h.Z ∅) V))
    (G H : State g.X g.Y n → ℝ) (F : Config g.X n → ℝ)
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F μ)
    (hH : Measurable H) (hH0 : ∀ r, 0 ≤ H r)
    (hG : ∀ V, V₀ V → ∀ q ∈ chart t.τ,
      G (q, V) ≤ c₁ * ∫ γ, F (Collection.undo γ (q, V)).1 ∂h.π ∅ (q, V) + c₂ * H (q, V))
    (K : ℝ) (hK : ∀ V, V₀ V → ∀ᵐ q ∂g.conditionalFine φ t h.b U S (h.Z ∅) V, H (q, V) ≤ K)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∫ V, ∫ q, H (q, V) ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν ≤ s) :
    ∫⁻ V, ∫⁻ q, ENNReal.ofReal (G (q, V)) ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν ≤
      ENNReal.ofReal (c₁ * (e * ∫ x, F x ∂μ) + c₂ * s) := by
  have hR := lintegral_removal_le h φ t U S hw ν hν haem hlaw hsupp hprob H hH hH0 K hK hs
  have hF1 : ∫⁻ x, ENNReal.ofReal (F x) ∂μ = ENNReal.ofReal (∫ x, F x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0)).symm
  have hI : 0 ≤ ∫ x, F x ∂μ := integral_nonneg hF0
  refine (lintegral_omitted h φ t U S hw ν ω μ hν haem hbind hmap (e := ENNReal.ofReal e)
    (c₁ := ENNReal.ofReal c₁) (c₂ := ENNReal.ofReal c₂) hgain hlaw hsupp
    (fun r => ENNReal.ofReal (G r)) hF.ennreal_ofReal
    (H := fun r => ENNReal.ofReal (H r)) hH.ennreal_ofReal (fun V hV q hq => ?_) hR).trans_eq ?_
  · refine (ENNReal.ofReal_le_ofReal (hG V hV q hq)).trans ?_
    have hint : 0 ≤ ∫ γ, F (Collection.undo γ (q, V)).1 ∂h.π ∅ (q, V) :=
      integral_nonneg fun γ => hF0 _
    rw [ENNReal.ofReal_add (mul_nonneg hc₁ hint) (mul_nonneg hc₂ (hH0 _)),
      ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂]
    refine add_le_add (mul_le_mul_right ?_ _) le_rfl
    by_cases hi : Integrable (fun γ => F (Collection.undo γ (q, V)).1) (h.π ∅ (q, V))
    · exact (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun γ => hF0 _)).le
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
  · rw [hF1, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
      ← ENNReal.ofReal_add (mul_nonneg hc₁ (mul_nonneg he hI)) (mul_nonneg hc₂ hs0)]

end SigmaModel.GradProjectionOmissions
