module

public import SigmaModel.Proofs.FieldLimit.Coupling.HeatProfiles

/-! Deterministic budgets for FieldDyadicDrift, L7892–L7896 and L8062–L8081. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

noncomputable local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance

theorem jet_mono {i j : ℕ} (h : i ≤ j) (f : E2 → ℝ) :
    fieldJet i f ≤ fieldJet j f := by
  unfold fieldJet
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun _ _ _ => zero_le)

theorem lap_jet {f : E2 → ℝ} (hf : ContDiff ℝ 4 f) (hj : fieldJet 4 f < ⊤) :
    ContDiff ℝ 1 (fieldLap f) ∧
      fieldJet 1 (fieldLap f) ≤
        ENNReal.ofReal (2 * ‖FieldCouplingProof.laplacianTrace‖) * fieldJet 4 f := by
  refine ⟨FieldCouplingProof.fieldLap_contDiff (j := 1) (hf.of_le (by norm_num)), ?_⟩
  have h := fieldJet_le_of_pointwise (j := 1) (f := fieldLap f)
    (A := ‖FieldCouplingProof.laplacianTrace‖ * (fieldJet 4 f).toReal)
    (by positivity) ?_
  · rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, ← mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hj.ne] at h
    exact h
  · intro i hi x
    have hi' : i + 2 ≤ 4 := by omega
    calc
      _ ≤ (1 + ‖x‖)^8 * (‖FieldCouplingProof.laplacianTrace‖ *
          ‖iteratedFDeriv ℝ (i + 2) f x‖) := by
        gcongr
        exact FieldCouplingProof.fieldLap_jet_bound
          (hf.of_le (by exact_mod_cast hi')) x
      _ ≤ _ := by rw [mul_left_comm]; gcongr; exact fieldJet_pointwise hi' hj x

theorem lap_jet_uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E2 → ℝ), ContDiff ℝ 4 f →
    fieldJet 4 f < ⊤ →
    ContDiff ℝ 1 (fieldLap f) ∧ fieldJet 1 (fieldLap f) ≤ ENNReal.ofReal C * fieldJet 4 f :=
  ⟨2 * ‖FieldCouplingProof.laplacianTrace‖, by positivity, fun _ hf hj => lap_jet hf hj⟩

end SigmaModel.FieldDyadicDrift
