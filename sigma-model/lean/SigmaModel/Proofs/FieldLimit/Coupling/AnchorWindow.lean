module

public import SigmaModel.Proofs.FieldLimit.Coupling.Shift
public import SigmaModel.Proofs.FieldLimit.Coupling.MeshIntegral

/-! # The anchor and spin samples on the shifted window, L8181–L8185. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace SigmaModel.FieldCouplingProof

variable {n R J : ℕ} [NeZero R] {Ω : Type} [MeasurableSpace Ω]

omit [NeZero R] in
theorem anchorDir_eq_config (β r B : ℝ) (h : E2 → ℝ)
    (q : ℝ≥0 → Config (Site R R) n) :
    anchorDir β r B h q = ‖fieldSpinValue β r B h (q 0)‖⁻¹ • fieldSpinValue β r B h (q 0) := by
  simp [anchorDir, anchor, fieldSpinValue, rescaledField]

theorem measurable_anchorDir (β r B : ℝ) {h : E2 → ℝ} (hh : Integrable h)
    (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : ∀ t, Measurable (q t)) :
    Measurable (fun o => anchorDir β r B h (fun t => q t o)) := by
  simp_rw [anchorDir_eq_config]
  have h := (continuous_fieldSpinValue β r B hh).measurable.comp (hq 0)
  exact h.norm.inv.smul h

theorem anchorDir_initial_measurable (β r B : ℝ) {h : E2 → ℝ} (hh : Integrable h)
    (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : ∀ t, Measurable (q t))
    (θ T : ℝ) (hθ : 0 ≤ θ) (hT : 0 ≤ T) (m : ℕ) :
    @Measurable Ω (Amb n) (fieldMeshFiltration q hq θ T hθ hT m 0) _
      (fun o => anchorDir β r B h (fun t => q t o)) := by
  have hq0 : @Measurable Ω (Config (Site R R) n)
      (fieldMeshFiltration q hq θ T hθ hT m 0) _ (q 0) := by
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (q 0) inferInstance ≤
      ⨆ (t : ℝ≥0) (_ : t ≤ (θ * fieldMeshTime T m 0).toNNReal),
        MeasurableSpace.comap (q t) inferInstance
    exact le_iSup_of_le 0 (le_iSup_of_le zero_le le_rfl)
  let _ : MeasurableSpace Ω := fieldMeshFiltration q hq θ T hθ hT m 0
  simp_rw [anchorDir_eq_config]
  have h := (continuous_fieldSpinValue β r B hh).measurable.comp hq0
  exact h.norm.inv.smul h

theorem unit_of_uniform_direction (P : Measure Ω) (E : Ω → Amb n) (hE : Measurable E)
    (hdir : P.map E = (sphUnif n).map Subtype.val) : ∀ᵐ o ∂P, ‖E o‖ = 1 := by
  have hs : MeasurableSet {z : Amb n | ‖z‖ = 1} :=
    measurableSet_eq_fun measurable_norm measurable_const
  have ht : ∀ᵐ z ∂(P.map E), ‖z‖ = 1 := by
    rw [hdir, ae_map_iff measurable_subtype_coe.aemeasurable hs]
    exact ae_of_all _ fun x => by simp
  exact (ae_map_iff hE.aemeasurable hs).mp ht

theorem measurable_spinSamples (β r B : ℝ) (h : E2 → ℝ)
    (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ) (hh : Integrable h)
    (hf : ∀ i, Integrable (f i)) (q : ℝ≥0 → Ω → Config (Site R R) n)
    (hq : ∀ t, Measurable (q t)) :
    Measurable (fun o => fieldSpinSamples β r B h f τ (fun u => q u o)) := by
  have hm : Measurable (fun o => ((fun i => q (τ i * r ^ 2 / β).toNNReal o), q 0 o)) :=
    (measurable_pi_iff.mpr fun i => hq _).prodMk (hq 0)
  have he := (measurable_fieldSamplesOfObservations (n := n) (R := R) β r B hh hf).comp hm
  have hread := measurable_snd.comp he
  convert hread using 1
  funext o
  exact (congrArg Prod.snd (fieldSamplesOfObservations_eq β r B h f τ hf (fun u => q u o))).symm

/-- Rewrite the time-shifted original sample in the release times of the
stopped heat tests. -/
theorem shifted_spinSamples_coord (β r B : ℝ) (h : E2 → ℝ)
    (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ) (hf : ∀ i, Integrable (f i))
    (q : ℝ≥0 → Config (Site R R) n) (s : ℝ) (hs : 0 ≤ s)
    (hβ : 0 < β) (i : Fin J) (j : Fin n) (ht : 0 ≤ τ i) :
    fieldSpinSamples β r B h f τ (fun u => q (u + (s * pointTime β r).toNNReal)) (i, j) =
      (fieldSpinValue β r B (f i) (q ((pointTime β r * (s + τ i)).toNNReal)) -
        (∫ x, f i x) • fieldSpinValue β r B h (q ((pointTime β r * s).toNNReal))) j := by
  simp only [fieldSpinSamples, WithLp.ofLp_toLp, fieldAnchoredValue_eq β r B h (f i) (hf i)]
  have hθ : 0 ≤ pointTime β r := div_nonneg (sq_nonneg _) hβ.le
  have he : (τ i * r ^ 2 / β).toNNReal + (s * pointTime β r).toNNReal =
      (pointTime β r * (s + τ i)).toNNReal := by
    rw [show τ i * r ^ 2 / β = τ i * pointTime β r by unfold pointTime; ring]
    rw [← Real.toNNReal_add (mul_nonneg ht hθ) (mul_nonneg hs hθ)]
    congr 1
    ring
  rw [he, zero_add, mul_comm s]

end SigmaModel.FieldCouplingProof
