module

public import Phi44Eps.Statements.S10.Comparison
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S10.LateLaw.Rotate
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# Differences of signed configurations and an orthogonal transformation

Paper `paper/phi44eps.tex`, lines 3410–3420 and 3452–3460. The norm of the difference of two signed measures on configurations, the second one transformed by an orthogonal map, is at most a constant times the sum of the two norms.
The same holds for the differences of two laws of a displacement, with the norm `‖·‖₁` on the right.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LateFixed

open KernelNorm LatticeOps

variable {m : ℕ}

private theorem configForm_homogeneous (μ : SignedMeasure (Fin m → Space)) : IsHomogeneousForm fun _ q => configForm μ q := fun _ _ q _ c => by
  have h : tupleInt (fun i z => c * q i z) = fun z => c ^ m * tupleInt q z := by
    funext z
    simp only [tupleInt, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, integral_const_mul]
  change configForm μ (fun i z => c * q i z) = c ^ m * configForm μ q
  rw [configForm_eq, configForm_eq, h]
  exact VectorMeasure.integral_fun_smul _ _ (c ^ m) (tupleInt q)

private theorem tupleInt_rotate (O : Space ≃ₗᵢ[ℝ] Space) (q : Fin m → Space → ℝ) (z : Fin m → Space) : tupleInt q (rotateConfig O z) = tupleInt (fun i => q i ∘ O) z := by
  rw [tupleInt, tupleInt, ← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding]
  simp only [rotateConfig, Function.comp_apply, map_add]

/-- The norm of a difference of signed measures on configurations, the second one transformed by an orthogonal map. -/
theorem configNorm_sub_rotate_le (hm : 1 ≤ m) (O : Space ≃ₗᵢ[ℝ] Space) (μ ν : SignedMeasure (Fin m → Space)) :
    configNorm (μ - ν.map (rotateConfig O)) ≤ configNorm μ + ENNReal.ofReal (9 ^ m * 9 ^ (40 * m)) * configNorm ν := by
  have h : configNorm (μ - ν.map (rotateConfig O)) = formNorm ((fun _ q => configForm μ q : SourceForm m) - rotateForm O fun _ q => configForm ν q) := by
    refine formNorm_congr fun g a q hq => ?_
    have ht := isTuple_unitTest hq ⟨0, hm⟩
    have hc := ht.continuous_tupleInt.measurable
    have hb := ht.abs_tupleInt_le
    change configForm (μ - ν.map (rotateConfig O)) q = configForm μ q - configForm ν fun i => q i ∘ O
    rw [configForm_eq, configForm_eq, configForm_eq, integral_sub_bdd _ _ hc hb, integral_map_bdd _ (measurable_rotateConfig O) hc hb]
    simp only [tupleInt_rotate]
  rw [h]
  exact (formNorm_sub_le _ (measurable_testSup hm μ)).trans (add_le_add le_rfl (formNorm_rotate O (configForm_homogeneous ν)))

/-! ### Laws of a displacement -/

private theorem signedDiff_variation_le {X : Type*} [MeasurableSpace X] (P P' : Measure X) : (signedDiff P P').variation ≤ P + P' := by
  classical
  unfold signedDiff
  split_ifs with h
  · have := h.1
    have := h.2
    refine VectorMeasure.variation_sub_le.trans ?_
    rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure]
  · rw [VectorMeasure.variation_zero]
    exact Measure.zero_le _

private theorem diam_displacement (v : Space) : configDiam (displacementConfig v) = ‖v‖ := by
  refine le_antisymm (configDiam_le (norm_nonneg v) fun i j => ?_) ?_
  · fin_cases i <;> fin_cases j <;> simp [displacementConfig]
  · simpa [displacementConfig] using dist_le_configDiam (displacementConfig v) 1 0

private theorem displacementNormOne_rotate (O : Space ≃ₗᵢ[ℝ] Space) (P : Measure Space) : displacementNormOne (P.map O) = displacementNormOne P := by
  rw [displacementNormOne, displacementNormOne]
  refine (O.toHomeomorph.measurableEmbedding.lintegral_map _).trans ?_
  exact lintegral_congr fun v => by
    change ENNReal.ofReal ((1 + ‖O v‖) ^ 400) = _
    rw [O.norm_map]

/-- The norm of the difference of two laws of a displacement, the second one transformed by an orthogonal map. -/
theorem exists_displacement_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (O : Space ≃ₗᵢ[ℝ] Space) (P P' : Measure Space),
    displacementNorm (signedDiff P (P'.map O)) ≤ C * (displacementNormOne P + displacementNormOne P') := by
  obtain ⟨C, hC⟩ := kernelCalculusNorms 2 (by norm_num)
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun O P P' => ((hC _).2).trans (mul_le_mul' le_rfl ?_)⟩
  have h1 : ((signedDiff P (P'.map O)).map displacementConfig).variation ≤ (P + P'.map O).map displacementConfig :=
    VectorMeasure.variation_map_le.trans (Measure.map_mono (signedDiff_variation_le _ _) measurable_displacementConfig)
  refine (lintegral_mono' h1 le_rfl).trans ?_
  refine (lintegral_map_le _ measurable_displacementConfig.aemeasurable).trans ?_
  simp only [diam_displacement]
  rw [lintegral_add_measure]
  exact add_le_add le_rfl (displacementNormOne_rotate O P').le

end Phi44Eps.Proofs.LateFixed
