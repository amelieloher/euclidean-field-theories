module

public import YMFlow.M2.Proofs.FixedField.S1.Bounds

/-!
# l.fixedfield, Step 1: measurability of the integrands

`continuousOn_logT` and `aesm_free` are copied for l.fixedfield from `Proofs/Output/LapInt.lean` (itself
from `LaplaceAsymp/CV/Region.lean`), with this folder's `extT`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped Matrix.Norms.Frobenius Topology

open YMFlow.Lib.Haar (haarField_map_lr map_mul_right_haar)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem mp_mulRight {ι : Type} [Fintype ι] (b : ι → SU N) :
    MeasurePreserving (fun x : ι → SU N => fun f => x f * b f) (Measure.pi fun _ : ι => haarSU N)
      (Measure.pi fun _ : ι => haarSU N) := by
  haveI := isProbabilityMeasure_haarSU N
  set φ : (ι → SU N) ≃ₜ (ι → SU N) := Homeomorph.piCongrRight fun f => Homeomorph.mulRight (b f)
  have hφ : (⇑φ : (ι → SU N) → (ι → SU N)) = fun x f => x f * b f := rfl
  have hmap : (Measure.pi fun _ : ι => haarSU N).map φ = Measure.pi fun _ : ι => haarSU N := by
    have := haarField_map_lr (ι := ι) (fun g => YMFlow.Lib.Haar.Tree.map_mul_left_haar g)
      (fun g => map_mul_right_haar _ g) (fun _ => 1) b
    rw [hφ]; simpa using this
  rw [← hφ]
  exact ⟨φ.continuous.measurable, hmap⟩

end YMFlow.M2.Proofs.FixedField.S1
