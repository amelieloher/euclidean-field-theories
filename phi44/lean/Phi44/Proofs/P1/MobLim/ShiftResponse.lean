module

public import Phi44.Proofs.P1.MobLim.ShiftGraph
public import Phi44.Proofs.P1.MobLim.Slow
import Phi44.Proofs.P1.MobLim.Form
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Translation invariance of the slow compression

Both terms in the shifted form and the mean-gradient source transform
under spatial translations, as used at paper lines 5019 and 5027.
-/

open Filter MeasureTheory
open scoped InnerProductSpace

namespace Phi44.Proofs.MobLim

variable {μ : Measure Field} (hμ : IsTranslationInvariant μ)

private theorem shiftObservable_cancel (a : Site) (F : L2 μ) :
    shiftObservable hμ a (shiftObservable hμ (-a) F) = F := by
  apply Lp.ext
  have ha := fieldShift_preserving hμ a
  filter_upwards [shiftObservable_ae hμ a (shiftObservable hμ (-a) F),
    ha.quasiMeasurePreserving.ae_eq_comp (shiftObservable_ae hμ (-a) F)] with φ h₁ h₂
  have he : shiftField (-a) (shiftField a φ) = φ := by
    funext x
    simp [shiftField]
  exact h₁.trans (h₂.trans (congrArg (F : Field → ℝ) he))

private theorem shiftVector_cancel (a : Site) (V : VecL2 μ) :
    shiftVector hμ a (shiftVector hμ (-a) V) = V := by
  apply Lp.ext
  have ha := fieldShift_preserving hμ a
  filter_upwards [shiftVector_ae hμ a (shiftVector hμ (-a) V),
    ha.quasiMeasurePreserving.ae_eq_comp (shiftVector_ae hμ (-a) V)] with φ h₁ h₂
  have he : shiftField (-a) (shiftField a φ) = φ := by
    funext x
    simp [shiftField]
  rw [h₁]
  simp only [Function.comp_apply] at h₂
  rw [h₂, he]
  ext x
  simp only [realShift_apply, sub_neg_eq_add, sub_add_cancel]

private theorem shift_spinSpan (a : Site) {F : L2 μ} (hF : F ∈ spinSpan μ) :
    shiftObservable hμ a F ∈ spinSpan μ := by
  let A := (shiftObservable hμ a).toContinuousLinearMap
  have hs : spinSet μ ⊆ (spinSpan μ).toSubmodule.comap A.toLinearMap := by
    rintro G ⟨x, hx⟩
    apply (Submodule.le_topologicalClosure _)
    apply Submodule.subset_span
    refine ⟨x + a, ?_⟩
    have ha := fieldShift_preserving hμ a
    exact (shiftObservable_ae hμ a G).trans (ha.quasiMeasurePreserving.ae_eq_comp hx)
  have hc : IsClosed ((spinSpan μ).toSubmodule.comap A.toLinearMap : Set (L2 μ)) :=
    (spinSpan μ).isClosed'.preimage A.continuous
  exact closure_minimal (Submodule.span_le.2 hs) hc hF

private theorem shift_orthogonal (a : Site) {F : L2 μ}
    (hF : F ∈ (spinSpan μ).toSubmoduleᗮ) :
    shiftObservable hμ a F ∈ (spinSpan μ).toSubmoduleᗮ := by
  intro G hG
  rw [← shiftObservable_cancel hμ a G, (shiftObservable hμ a).inner_map_map]
  exact hF _ (shift_spinSpan hμ (-a) hG)

private theorem shiftVector_inner (a : Site) (V W : VecL2 μ) :
    ⟪shiftVector hμ a V, shiftVector hμ a W⟫_ℝ = ⟪V, W⟫_ℝ := by
  simp only [MeasureTheory.L2.inner_def]
  have ha := fieldShift_preserving hμ a
  have ha' := integral_map ha.measurable.aemeasurable (by rw [ha.map_eq]; exact (Lp.aestronglyMeasurable V).inner (Lp.aestronglyMeasurable W) :
    AEStronglyMeasurable (fun φ => ⟪V φ, W φ⟫_ℝ) (μ.map (shiftField a)))
  rw [ha.map_eq] at ha'
  rw [ha']
  apply integral_congr_ae
  filter_upwards [shiftVector_ae hμ a V, shiftVector_ae hμ a W] with φ hV hW
  rw [hV, hW, (realShift a).inner_map_map]

variable [IsProbabilityMeasure μ]

private theorem shift_mean (a : Site) (V : VecL2 μ) :
    meanGrad μ (shiftVector hμ a V) = realShift a (meanGrad μ V) := by
  simp only [meanGrad]
  have ha := fieldShift_preserving hμ a
  have ha' := integral_map ha.measurable.aemeasurable (by rw [ha.map_eq]; exact Lp.aestronglyMeasurable V :
    AEStronglyMeasurable (V : Field → Ell2) (μ.map (shiftField a)))
  rw [ha.map_eq] at ha'
  rw [integral_congr_ae (shiftVector_ae hμ a V), (realShift a).integral_comp_comm, ← ha']

private theorem shift_const (a : Site) (f : Ell2) :
    shiftVector hμ a (Lp.const 2 μ f) = Lp.const 2 μ (realShift a f) := by
  apply Lp.ext
  have ha := fieldShift_preserving hμ a
  filter_upwards [shiftVector_ae hμ a (Lp.const 2 μ f), Lp.coeFn_const 2 μ (realShift a f),
    ha.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ f)] with φ h₁ h₂ h₃
  exact h₁.trans ((congrArg (realShift a) h₃).trans h₂.symm)

private theorem shift_centred (a : Site) (V : VecL2 μ) :
    centredField μ (shiftVector hμ a V) = shiftVector hμ a (centredField μ V) := by
  simp only [centredField, shift_mean, map_sub, shift_const]

/-- Translation commutes with the bounded compression of the shifted slow
form. -/
public theorem slowCompression_commutes_shift (hμ : IsTranslationInvariant μ) {C s : ℝ} (hs : 0 < s) (hc : GradientClosable μ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (a : Site) (f : Ell2) :
    slowCompression hs hC (realShift a f) = realShift a (slowCompression hs hC f) := by
  let r := slowResponseGraph hs hC f
  let q := slowResponseGraph hs hC (realShift a f)
  let r' := (shiftObservable hμ a r.1, shiftVector hμ a r.2)
  obtain ⟨hr, hrp, hrform⟩ := slowResponseGraph_spec hs hC f
  obtain ⟨hq, hqp, hqform⟩ := slowResponseGraph_spec hs hC (realShift a f)
  have hr' : r' ∈ gradGraph μ := gradGraph_shift hμ a hr
  have hrp' : r'.1 ∈ (spinSpan μ).toSubmoduleᗮ := shift_orthogonal hμ a hrp
  have hform (G : L2 μ) (W : VecL2 μ) (hG : (G, W) ∈ gradGraph μ)
      (hp : G ∈ (spinSpan μ).toSubmoduleᗮ) :
      ⟪centredField μ r'.2, centredField μ W⟫_ℝ + s * ⟪r'.1, G⟫_ℝ =
        ⟪realShift a f, meanGrad μ W⟫_ℝ := by
    let G' := shiftObservable hμ (-a) G
    let W' := shiftVector hμ (-a) W
    have hf := hrform G' W' (gradGraph_shift hμ (-a) hG) (shift_orthogonal hμ (-a) hp)
    change ⟪centredField μ (shiftVector hμ a r.2), centredField μ W⟫_ℝ +
      s * ⟪shiftObservable hμ a r.1, G⟫_ℝ = _
    rw [← shiftVector_cancel hμ a W, ← shiftObservable_cancel hμ a G, shift_centred, shift_centred,
      shiftVector_inner, (shiftObservable hμ a).inner_map_map, shift_mean, (realShift a).inner_map_map]
    exact hf
  let ψ := q.1 - r'.1
  let Z := q.2 - r'.2
  have hz : (ψ, Z) ∈ gradGraph μ := (gradGraph μ).sub_mem hq hr'
  have hp : ψ ∈ (spinSpan μ).toSubmoduleᗮ := Submodule.sub_mem _ hqp hrp'
  have h₁ := hqform ψ Z hz hp
  have h₂ := hform ψ Z hz hp
  have hcenter : centredField μ Z = centredField μ q.2 - centredField μ r'.2 := by
    have hmean : meanGrad μ Z = meanGrad μ q.2 - meanGrad μ r'.2 := by
      simp only [Z, meanGrad]
      rw [integral_congr_ae (Lp.coeFn_sub _ _)]
      exact integral_sub ((Lp.memLp q.2).integrable (by norm_num)) ((Lp.memLp r'.2).integrable (by norm_num))
    simp only [centredField, hmean, Z, map_sub]
    abel
  have he : ‖centredField μ Z‖ ^ 2 + s * ‖ψ‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq (centredField μ Z), ← real_inner_self_eq_norm_sq ψ]
    conv_lhs =>
      congr
      · lhs
        rw [hcenter]
      · rw [show ψ = q.1 - r'.1 from rfl, inner_sub_left]
    rw [inner_sub_left]
    linarith only [h₁, h₂]
  have hf : ψ = 0 := by
    by_contra hn
    have hpos : 0 < s * ‖ψ‖ ^ 2 := mul_pos hs (sq_pos_of_pos (norm_pos_iff.mpr hn))
    linarith only [he, hpos, sq_nonneg ‖centredField μ Z‖]
  have hv : q.2 = r'.2 := sub_eq_zero.mp (hc Z (hf ▸ hz))
  rw [slowCompression_apply, slowCompression_apply]
  change meanGrad μ q.2 = realShift a (meanGrad μ r.2)
  rw [hv]
  exact shift_mean hμ a r.2

end Phi44.Proofs.MobLim
