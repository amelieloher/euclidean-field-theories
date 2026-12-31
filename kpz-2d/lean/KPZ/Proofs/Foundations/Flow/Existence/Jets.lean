module

public import KPZ.Defs.Heights
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import KPZ.Proofs.Foundations.Flow.Stationary.SmoothMeasurable
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurable spatial derivatives for the KPZ drift

On smooth heights, differentiation is a Borel map into the space of
continuous multilinear fields with the compact-open topology.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.FlowExistence

public abbrev Jet (j : ℕ) := Plane [×j]→L[ℝ] ℝ

public noncomputable instance (j : ℕ) : MeasurableSpace (Jet j) := borel _
public instance (j : ℕ) : BorelSpace (Jet j) := ⟨rfl⟩
public instance (j : ℕ) : SecondCountableTopology (Jet j) := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Plane ℝ).toHomeomorph.secondCountableTopology
  | succ j ih =>
    let := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Plane) ℝ).toHomeomorph.secondCountableTopology

private abbrev SmoothHeight := {h : Height // ContDiff ℝ (⊤ : ℕ∞) h}

private noncomputable def smoothJet (j : ℕ) (h : SmoothHeight) : C(Plane, Jet j) :=
  ⟨iteratedFDeriv ℝ j h.1, h.2.continuous_iteratedFDeriv (by simp)⟩

private theorem measurable_smoothJet (j : ℕ) : Measurable (smoothJet j) := by
  induction j with
  | zero =>
    apply ContinuousMap.measurable_iff_eval.2
    intro x
    simp only [smoothJet, ContinuousMap.coe_mk, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ Plane ℝ).symm.continuous.measurable.comp
      ((ContinuousMap.measurable_eval x).comp measurable_subtype_coe)
  | succ j ih =>
    have hm := measurable_fderiv_with_param ℝ
      (continuous_eval : Continuous fun p : C(Plane, Jet j) × Plane => p.1 p.2)
    apply ContinuousMap.measurable_iff_eval.2
    intro x
    simp only [smoothJet, ContinuousMap.coe_mk, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Plane) ℝ).symm.continuous.measurable.comp
      (hm.comp (ih.prodMk measurable_const))

/-- The spatial jet as a Borel function of the height, extended by zero off smooth heights. -/
public noncomputable def spatialJet (j : ℕ) : Height → C(Plane, Jet j) :=
  Function.extend (Subtype.val : SmoothHeight → Height) (smoothJet j) 0

public theorem measurable_spatialJet (j : ℕ) : Measurable (spatialJet j) :=
  (MeasurableEmbedding.subtype_coe StationaryProof.measurableSet_smooth).measurable_extend
    (measurable_smoothJet j) measurable_const

public theorem spatialJet_apply (j : ℕ) {h : Height} (hs : ContDiff ℝ (⊤ : ℕ∞) h) (x : Plane) :
    spatialJet j h x = iteratedFDeriv ℝ j h x := by
  change Function.extend (Subtype.val : SmoothHeight → Height) (smoothJet j) 0
    (Subtype.val (⟨h, hs⟩ : SmoothHeight)) x = _
  rw [Subtype.val_injective.extend_apply]
  rfl

end KPZ.Foundations.FlowExistence
