module

public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Proofs.Grad.HistoryCoupling.Bounds
public import SigmaModel.Proofs.Stiff.RegularSize.MovingFrame

/-!
# Residual spin moments used in CalCancelContraction, P2:L4891–4896 and P2:L4940–4942
Readout errors and compact coupling errors are evaluated under the same joint measure.
-/

public section

namespace SigmaModel.CalCancelContraction

open MeasureTheory Compact Stiff Grad GradHistoryCoupling
open scoped NNReal ENNReal

theorem regular_read_distance {g : Grid} {d : ℕ}
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hE : Stiff.IsFrame (D.pred V) E) (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ ≤ 1)
    (z : EuclidCoords g.X d) (x : g.X) :
    ‖D.q V E z x - D.pred V x‖ ≤ 2 * ‖euclidSite z x‖ := by
  let u := cutCoord D.trunc D.tests.τ (euclidSite z x)
  obtain ⟨e, he⟩ := (hE x).2.1
  have hu : ‖u‖ ≤ 1 := (RegularSizeEstimate.norm_cutCoord_le_upper D.trunc hτ _).trans
    (by linarith)
  have h : ‖u‖ ≤ ‖euclidSite z x‖ := by
    unfold u cutCoord
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (D.trunc.bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.trunc.bounds _).2
  exact (RegularSizeEstimate.norm_spinAt_sub_prediction (hE x).1
    (by rw [he]; exact e.norm_map u) hu).trans (mul_le_mul_of_nonneg_left h zero_le_two)

/-- Under a probability measure, the first absolute moment is at most the second norm. -/
theorem integral_norm_le_euclidLp_two {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} (h : MemLp f 2 μ) :
    Integrable (fun z => ‖f z‖) μ ∧ ∫ z, ‖f z‖ ∂μ ≤ euclidLp μ 2 f := by
  have h1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ := memLp_const _
  refine ⟨h.norm.integrable (by norm_num), ?_⟩
  have he : euclidLp μ 2 (fun z => ‖f z‖) = euclidLp μ 2 f := by
    unfold euclidLp
    rw [eLpNorm_norm f h.aestronglyMeasurable]
  have hc : euclidLp μ 2 (fun _ : Ω => (1 : ℝ)) = 1 := by
    unfold euclidLp
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
    simp
  simpa only [mul_one, he, hc] using integral_mul_le_euclidLp h.norm h1

/-- The compact spin inherits the pointwise prediction error of the Euclidean readout,
plus the wall coupling error. This is the first-moment version of P2:L4891. -/
theorem compact_prediction_first_moment {g : Grid} {d : ℕ}
    {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    {w : g.Y → Amb (d+1)} {u : EuclidCoords g.X d → EuclidCoords g.X d}
    {a B c : ℝ} {ν : Measure (EuclidCoords g.X d × Grad.SpinVelocity g d)}
    (h : GradCompactCoupling D V E w u a B c ν)
    (hE : Stiff.IsFrame (D.pred V) E) (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ ≤ 1)
    (x : g.X) {M : ℝ}
    (hM : MemLp (fun z => euclidSite z x) 2 (euclidLaw D.b (D.W V E)))
    (hm : euclidLp (euclidLaw D.b (D.W V E)) 2 (fun z => euclidSite z x) ≤ M) :
    (∫ z, ‖(z.2.1 x : Amb (d+1)) - D.pred V x‖ ∂ν) ≤ B * Real.exp (-c * D.b) + 2 * M := by
  have : IsProbabilityMeasure ν := h.1
  have hprob : IsProbabilityMeasure (euclidLaw D.b (D.W V E)) := by
    rw [← h.2.1]
    exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  let _ := hprob
  obtain ⟨hed, hfirst⟩ := integral_norm_le_euclidLp_two ((h.2.2.2.2.1 x).2.1)
  have hfirst' := hfirst.trans (h.2.2.2.2.1 x).2.2.2.2.1
  obtain ⟨hEu, hEu'⟩ := integral_norm_le_euclidLp_two
    (μ := euclidLaw D.b (D.W V E)) hM
  have hEuMap : Integrable (fun z => ‖euclidSite z x‖) (ν.map Prod.fst) := h.2.1 ▸ hEu
  have hint : Integrable (fun z => ‖euclidSite z.1 x‖) ν :=
    hEuMap.comp_measurable measurable_fst
  have hread : (∫ z, ‖euclidSite z.1 x‖ ∂ν) ≤ M := by
    rw [← integral_map measurable_fst.aemeasurable hEuMap.aestronglyMeasurable, h.2.1]
    exact hEu'.trans hm
  have hmeas : AEStronglyMeasurable (fun z => ‖(z.2.1 x : Amb (d+1)) - D.pred V x‖) ν := by
    apply Continuous.aestronglyMeasurable
    fun_prop
  have hdom (z : EuclidCoords g.X d × Grad.SpinVelocity g d) :
      ‖(z.2.1 x : Amb (d+1)) - D.pred V x‖ ≤
        ‖(z.2.1 x : Amb (d+1)) - D.q V E z.1 x‖ + 2 * ‖euclidSite z.1 x‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (D.q V E z.1 x) _).trans
      (add_le_add_right (regular_read_distance D V E hE hτ hτ' z.1 x) _)
  have hob := hed.add (hint.const_mul 2)
  have hs : Integrable (fun z => ‖(z.2.1 x : Amb (d+1)) - D.pred V x‖) ν :=
    hob.mono' hmeas (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hdom z)
  calc
    _ ≤ ∫ z, ‖(z.2.1 x : Amb (d+1)) - D.q V E z.1 x‖ + 2 * ‖euclidSite z.1 x‖ ∂ν :=
      integral_mono hs hob hdom
    _ ≤ _ := by
      rw [integral_add hed (hint.const_mul 2), integral_const_mul]
      linarith

end SigmaModel.CalCancelContraction
