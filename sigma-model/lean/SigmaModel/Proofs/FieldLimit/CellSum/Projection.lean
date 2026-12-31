module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Point.Weak.ProjectionGeometry
public import SigmaModel.Proofs.Bg.Forms.FibreFields.KernelPairing
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-! Measurability of conditional gradient projection norms, L7580 and L8031.
Adapted from this repository's SigmaModel/Proofs/Point/Weak/ProjectContract.lean
to expose the positive-dimension result needed by FieldLiftCellSum. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace SigmaModel.FieldCellSum

open FormCalc Bg FibreFields

variable {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν]

local notation "Graph₀" => extGraph ℝ ν (fun _ => 1) 0
local notation "Span₁" => pointGradientSpan ν

local instance gradientSpanComplete {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) : CompleteSpace (pointGradientSpan ν) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [IsFiniteMeasure ν] in
private theorem gradientSpan_eq :
    Span₁ = ((Graph₀).map (WithLp.sndL 2 ℝ (FormSp ℝ ν 0)
      (FormSp ℝ ν 1)).toLinearMap).topologicalClosure := by
  unfold pointGradientSpan
  congr 1
  rw [← Submodule.span_eq ((Graph₀).map _)]
  congr 1
  ext d
  change (∃ f, WithLp.toLp 2 (f, d) ∈ Graph₀) ↔ ∃ p ∈ Graph₀, p.snd = d
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨WithLp.toLp 2 (f, d), hf, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.fst, by rw [show WithLp.toLp 2 (p.fst, p.snd) = p from rfl]; exact hp⟩

omit [IsFiniteMeasure ν] in
private theorem gradient_core_dense (a : ℕ → Smooth ℝ ι n 0)
    (ha : (Graph₀ : Set _) ⊆ closure (Set.range fun k => testPair ν (fun _ => 1) (a k))) :
    (Span₁ : Set _) ⊆ closure (Set.range fun k => (testPair ν (fun _ => 1) (a k)).snd) := by
  rw [gradientSpan_eq ν]
  apply closure_minimal _ isClosed_closure
  rintro d ⟨p, hp, rfl⟩
  have hc := (WithLp.sndL 2 ℝ (FormSp ℝ ν 0) (FormSp ℝ ν 1)).continuous
  have h := hc.continuousWithinAt.mem_closure_image (ha hp)
  rw [← Set.range_comp] at h
  exact h

private theorem core_mem_span (a : Smooth ℝ ι n 0) :
    (testPair ν (fun _ => 1) a).snd ∈ Span₁ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨(testPair ν (fun _ => 1) a).fst, (testPair_class ν (fun _ => 1) a).2.2⟩)
/-- The norm of the conditional gradient projection is measurable for positive spin dimension. -/
theorem measurable_projection {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site t w)) (U : Config (Site t w) n → Idx (Site t w) n 1 → ℝ)
    (hU : Measurable U) : Measurable (pointProjectionNorm β Q U) := by
  obtain ⟨K, hK, hKe⟩ := CondLawKernel.proof n t w hn β Q
  let κ : Kernel (Config (Site t w) n) (Config Q n) :=
    ⟨K ∘ exterior Q, K.measurable.comp (Measurable.of_eval fun x => measurable_pi_apply x.val)⟩
  let : IsMarkovKernel κ := ⟨fun η => hK.isProbabilityMeasure (exterior Q η)⟩
  have hk (η : Config (Site t w) n) : κ η = condLaw β Q η := hKe η
  obtain ⟨a, ha⟩ := exists_common_core (𝕜 := ℝ) (ι := Q) (n := n) (p := 0) (fun _ => 1)
  let v (η : Config (Site t w) n) (k : ℕ) := (testPair (κ η) (fun _ => 1) (a k)).snd
  let W (z : Config (Site t w) n × Config Q n) := boxArr Q U z.1 z.2
  have hW : Measurable W := Measurable.of_eval fun I =>
    (measurable_pi_apply _).comp (hU.comp (LawKernel.continuous_glue_joint Q).measurable)
  have hclass (k : ℕ) (η : Config (Site t w) n) :
      IsClass (v η k) ((a k).ext (fun _ => 1)) :=
    (testPair_class (κ η) (fun _ => 1) (a k)).2.1
  have hD (k : ℕ) : Measurable fun z : Config (Site t w) n × Config Q n =>
      (a k).ext (fun _ => 1) z.2 := by
    rw [← Smooth.val_d]
    exact ((SmoothFormClass.proof ℝ Q n 1 ((a k).d (fun _ => 1))
      (fun _ => 1)).2.1).measurable.comp measurable_snd
  let score (k : ℕ) (η : Config (Site t w) n) :=
    ENNReal.ofReal (2 * ⟪cls (κ η) (fun q => W (η, q)), v η k⟫_ℝ - ‖v η k‖ ^ 2)
  have hs (k : ℕ) : Measurable (score k) := by
    have hi := measurable_inner_cls_of_class κ W _ hW (hD k) _ (hclass k)
    have hm := measurable_norm_of_class κ _ _ (hD k) (hclass k)
    exact ((measurable_const.mul hi).sub (hm.pow_const 2)).ennreal_ofReal
  have he (η : Config (Site t w) n) :
      pointProjectionNorm β Q U η = Real.sqrt ((⨆ k, score k η).toReal) := by
    let P := pointGradientSpan (κ η)
    let : CompleteSpace P := gradientSpanComplete (κ η)
    let : P.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace P
    have hh := PointWeakAux.projection_norm_sq_eq_iSup P (cls (κ η) (fun q => W (η, q))) (v η)
      (fun k => core_mem_span (κ η) (a k)) (gradient_core_dense (κ η) a (ha (κ η)))
    change ENNReal.ofReal (‖P.starProjection (cls (κ η) (fun q => W (η, q)))‖ ^ 2) =
      ⨆ k, score k η at hh
    rw [← hh, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    let F (m : Measure (Config Q n)) :=
      ‖(pointGradientSpan m).starProjection (cls m (boxArr Q U η))‖
    exact congrArg F (hk η).symm
  rw [funext he]
  exact Real.continuous_sqrt.measurable.comp (Measurable.iSup hs).ennreal_toReal

end SigmaModel.FieldCellSum
