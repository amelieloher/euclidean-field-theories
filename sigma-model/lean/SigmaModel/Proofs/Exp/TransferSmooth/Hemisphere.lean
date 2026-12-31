module

public import SigmaModel.Defs.Exp.Step
public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Bg.Gauss.Sphere.GraphArea

/-! Measurability of the graph readout for `DensityTransferSmooth` (L1507). -/

public section

namespace SigmaModel.TransferSmooth

open GaussianCoordinates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The graph readout is measurable, including its value outside the unit ball. -/
theorem measurable_chartSpin {n : ℕ} (T : Sph n) :
    Measurable (fun z : Bg.SpinTangent T => chartSpin T (z : Amb n)) := by
  have hc := MeasurableEmbedding.subtype_coe
    (Metric.isClosed_sphere (x := (0 : Amb n)) (ε := (1 : ℝ))).measurableSet
  apply hc.measurable_comp_iff.mp
  change Measurable (fun z : Bg.SpinTangent T => (chartSpin T (z : Amb n) : Amb n))
  have h (z : Bg.SpinTangent T) : (chartSpin T (z : Amb n) : Amb n) =
      if ‖z‖ ≤ 1 then Bg.spinGraphChart T z else -(T : Amb n) := by
    by_cases hz : ‖z‖ ≤ 1
    · have ht : ‖tang (T : Amb n) (z : Amb n)‖ ≤ 1 := by rwa [tang_eq_self]
      rw [chartSpin, dite_eq_left ht, ite_eq_left hz]
      change Real.sqrt (1 - ‖tang (T : Amb n) (z : Amb n)‖ ^ 2) • (T : Amb n) +
        tang (T : Amb n) (z : Amb n) = _
      rw [tang_eq_self]
      rfl
    · have ht : ¬ ‖tang (T : Amb n) (z : Amb n)‖ ≤ 1 := by rwa [tang_eq_self]
      rw [chartSpin, dite_eq_right ht, ite_eq_right hz]
      rfl
  simp_rw [h]
  exact (Bg.SphereGraphArea.continuous_spinGraphChart T).measurable.ite
    (measurableSet_le continuous_norm.measurable measurable_const) measurable_const


/-- Measurability of the ambient graph readout. -/
theorem measurable_chartSpin_ambient {n : ℕ} (T : Sph n) :
    Measurable (chartSpin T) := by
  let proj : Amb n → Bg.SpinTangent T := fun v => ⟨tang (T : Amb n) v, tang_mem T v⟩
  have hp : Measurable proj :=
    (tangL (T : Amb n)).continuous.measurable.subtype_mk
  have he : chartSpin T = (fun z : Bg.SpinTangent T => chartSpin T (z : Amb n)) ∘ proj := by
    funext v
    apply Subtype.ext
    by_cases h : ‖tang (T : Amb n) v‖ ≤ 1
    · have h' : ‖tang (T : Amb n) (proj v : Amb n)‖ ≤ 1 := by
        rw [tang_eq_self]
        exact h
      rw [Function.comp_apply, chartSpin, dite_eq_left h, chartSpin, dite_eq_left h']
      change _ + tang (T : Amb n) v = _ + tang (T : Amb n) (proj v : Amb n)
      rw [tang_eq_self]
    · have h' : ¬ ‖tang (T : Amb n) (proj v : Amb n)‖ ≤ 1 := by
        rw [tang_eq_self]
        exact h
      rw [Function.comp_apply, chartSpin, dite_eq_right h, chartSpin, dite_eq_right h']
  rw [he]
  exact (measurable_chartSpin T).comp hp

end

end SigmaModel.TransferSmooth





