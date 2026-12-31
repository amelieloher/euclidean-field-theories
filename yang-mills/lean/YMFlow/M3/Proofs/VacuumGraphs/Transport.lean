module

public import YMFlow.M3.Proofs.VacuumGraphs.HessPhi
public import YMFlow.Lib.Laplace.RQ17
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import YMFlow.Lib.Laplace.RY1

/-!
# The library's Euclidean coordinates of the free links and the free coordinates

`T y = (p ↦ y(p.link, p.index))` from `EuclideanSpace ℝ (FreeT × LieIdx)` to `FreeLinkT → ℝ` preserves volume and
`j (T y) = extL y`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (jfld)
open YMFlow.Lib.Laplace (Tme Tme_apply)

open YMFlow MeasureTheory Filter Topology Set
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ}

theorem measurePreserving_Tme : MeasurePreserving (Tme b L N) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (FreeT b L × LieIdx N)
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : FreeLinkT b L N => ℝ)
    (YMFlow.Lib.Laplace.freeEquiv b L N).symm
  exact h2.comp h1

theorem integral_Tme (G : (FreeLinkT b L N → ℝ) → ℝ) :
    ∫ y, G (Tme b L N y) = ∫ w, G w :=
  measurePreserving_Tme.integral_comp' G

theorem continuous_Tme : Continuous (Tme b L N) := by
  refine continuous_pi fun p => ?_
  simp only [Tme_apply]
  exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

end YMFlow.M3.Proofs.VacuumGraphs
