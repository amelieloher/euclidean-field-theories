module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.Restart
public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Ring

/-!
# Restart of the Wiener driver

The path of the future increments of the driver has the Wiener law and is independent of the full past. Both
assertions are on path space.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace Phi44Eps.Proofs.Reversible.Flow

open Wiener

variable (ι : Type*) [Fintype ι]

theorem measurable_semigroupShiftDriver (s : ℝ≥0) :
    Measurable (semigroupShiftDriver s : WienerPath ι → WienerPath ι) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    ((continuous_eval_const (s + t)).sub
      (continuous_eval_const s)).measurable

private theorem wienerShift_comap_le (s u : ℝ≥0) :
    (wienerFiltration ι u : MeasurableSpace (WienerPath ι)).comap (semigroupShiftDriver s) ≤
      wienerFiltration ι (s + u) := by
  have he : wienerFiltration ι u =
      MeasurableSpace.comap (fun w : WienerPath ι => fun t : Iic u => w t.1) inferInstance :=
    Filtration.natural_eq_comap _ _ u
  rw [he, MeasurableSpace.comap_comp]
  have hm : Measurable[wienerFiltration ι (s + u)]
      (fun w : WienerPath ι => fun t : Iic u => semigroupShiftDriver s w t.1) := by
    let : MeasurableSpace (WienerPath ι) := wienerFiltration ι (s + u)
    apply measurable_pi_iff.2
    intro t
    have ht : s + t.1 ≤ s + u := add_le_add_right t.2 s
    have hs : s ≤ s + u := le_add_of_nonneg_right (zero_le : 0 ≤ u)
    exact (measurable_eval_wienerFiltration (ι := ι) ht).sub (measurable_eval_wienerFiltration (ι := ι) hs)
  exact hm.comap_le

private theorem wienerShift_increment_eq (s u v : ℝ≥0) :
    (fun w : WienerPath ι => semigroupShiftDriver s w v - semigroupShiftDriver s w u) =
      fun w => w (s + v) - w (s + u) := by
  funext w
  change w (s + v) - w s - (w (s + u) - w s) = _
  abel

/-- The Brownian future increment path has the original Wiener law. -/
theorem semigroupShiftDriver_map_wiener (s : ℝ≥0) :
    (wienerMeasure ι).map (semigroupShiftDriver s) = wienerMeasure ι := by
  let S : WienerPath ι → WienerPath ι := semigroupShiftDriver s
  have hS : Measurable S := measurable_semigroupShiftDriver ι s
  let μ := wienerMeasure ι
  have hp : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  refine (isWienerLaw_iff ι).mp ⟨hp, ?_, ?_, ?_⟩
  · have he : MeasurableSet {w : WienerPath ι | w 0 = 0} :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).preimage
        (continuous_eval_const 0).measurable
    rw [ae_map_iff hS.aemeasurable he]
    exact ae_of_all _ (semigroupShiftDriver_zero s)
  · intro u v huv
    have hm : Measurable (fun γ : WienerPath ι => γ v - γ u) :=
      ((continuous_eval_const v).sub (continuous_eval_const u)).measurable
    rw [Measure.map_map hm hS, Function.comp_def, wienerShift_increment_eq,
      map_increment_wienerMeasure ι (add_le_add_right huv s)]
    congr 2
    push_cast
    ring
  · intro u v huv
    let J (w : WienerPath ι) := w v - w u
    have hJ : Measurable J :=
      ((continuous_eval_const v).sub (continuous_eval_const u)).measurable
    have hInd := indep_past_wienerMeasure ι (add_le_add_right huv s)
    have h₁ := wienerShift_comap_le ι s u
    have h₂ : (MeasurableSpace.comap J inferInstance).comap S ≤
        MeasurableSpace.comap (fun w : WienerPath ι => w (s + v) - w (s + u)) inferInstance := by
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap (fun w => semigroupShiftDriver s w v -
        semigroupShiftDriver s w u) _ ≤ _
      rw [wienerShift_increment_eq]
    have h := indep_of_indep_of_le hInd h₁ h₂
    rw [Indep_iff] at h ⊢
    intro A B hA hB
    have hmA : MeasurableSet A := (wienerFiltration ι).le u A hA
    have hmB : MeasurableSet B := hJ.comap_le B hB
    rw [Measure.map_apply hS (hmA.inter hmB), Measure.map_apply hS hmA, Measure.map_apply hS hmB,
      preimage_inter]
    exact h _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩

/-- The future increment path is independent of the sigma algebra of all past evaluations. -/
theorem semigroupShiftDriver_indep_past (s : ℝ≥0) :
    Indep (wienerFiltration ι s)
      (MeasurableSpace.comap (semigroupShiftDriver s : WienerPath ι → WienerPath ι) inferInstance)
      (wienerMeasure ι) := by
  refine indep_of_indep_of_le_right ((isStandard_wienerMeasure ι).indep_past_of_future s) ?_
  rw [Wiener.measurableSpace_eq_comap_coe, MeasurableSpace.comap_comp]
  have hm : Measurable (fun (f : ι × ℝ≥0 → ℝ) (t : ℝ≥0) =>
      (WithLp.toLp 2 (fun i => f (i, t)) : EuclideanSpace ℝ ι)) :=
    measurable_pi_iff.2 fun t => (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (i, t))
  have he : (fun w : WienerPath ι => (w : ℝ≥0 → EuclideanSpace ℝ ι)) ∘
      (semigroupShiftDriver s : WienerPath ι → WienerPath ι) =
      (fun (f : ι × ℝ≥0 → ℝ) (t : ℝ≥0) =>
        (WithLp.toLp 2 (fun i => f (i, t)) : EuclideanSpace ℝ ι)) ∘
        (fun (w : WienerPath ι) (p : ι × ℝ≥0) => w (s + p.2) p.1 - w s p.1) := by
    funext w t
    ext i
    simp [semigroupShiftDriver]
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

end Phi44Eps.Proofs.Reversible.Flow
