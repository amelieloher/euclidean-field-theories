module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The norm of a dilated measure (paper, proof of Lemma 10.6 (iii), lines 3626–3636)

`configForm_dilate` is the change of variables `μ^u[q₁,…,q_ℓ] = u³ μ[q₁(u ·),…,q_ℓ(u ·)]`. If the right side is bounded by an integral of `s_μ(b)` with the kernel `dilationKernel`, then
`‖μ^u‖ ≤ C ‖μ‖` (`configNorm_dilate_le` in `Kernel.lean`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ}

public theorem lintegral_space_smul {u : ℝ} (hu : 0 < u) {f : Space → ℝ≥0∞} (hf : Measurable f) : ENNReal.ofReal (u ^ 3) * ∫⁻ x, f (u • x) = ∫⁻ x, f x := by
  have h1 : ∫⁻ x, f (u • x) = ∫⁻ y, f y ∂(Measure.map (fun x : Space => u • x) volume) := (lintegral_map hf (measurable_const_smul u)).symm
  have h2 : (Module.finrank ℝ Space) = 3 := by simp
  have hu3 : 0 < u ^ 3 := pow_pos hu 3
  rw [h1, show Measure.map (fun x : Space => u • x) volume = _ from Measure.map_addHaar_smul volume hu.ne', lintegral_smul_measure, h2, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hu3.le, abs_of_pos (inv_pos.2 hu3), mul_inv_cancel₀ hu3.ne', ENNReal.ofReal_one, one_mul]

public theorem tupleInt_dilate {u : ℝ} (hu : 0 < u) (q : Fin m → Space → ℝ) (z : Fin m → Space) :
    tupleInt q (fun i => u • z i) = u ^ 3 * tupleInt (fun i y => q i (u • y)) z := by
  have h2 : (Module.finrank ℝ Space) = 3 := by simp
  have hu3 : 0 < u ^ 3 := pow_pos hu 3
  have h := Measure.integral_comp_smul (volume : Measure Space) (fun a => ∏ i, q i (a + u • z i)) u
  rw [h2, abs_of_pos (inv_pos.2 hu3), smul_eq_mul] at h
  unfold tupleInt
  simp only [smul_add]
  rw [h, mul_inv_cancel_left₀ hu3.ne']

public theorem measurable_dilate (u : ℝ) : Measurable fun (z : Fin m → Space) i => u • z i := by fun_prop

/-- The change of variables for a dilated measure (line 3628). -/
public theorem configForm_dilate (hm : 1 ≤ m) (μ : SignedMeasure (Fin m → Space)) {u : ℝ} (hu : 0 < u) {a : Fin m → Space} {q : Fin m → Space → ℝ}
    (hq : ∀ i, IsUnitTest (a i) (q i)) : configForm (μ.map fun z i => u • z i) q = u ^ 3 * configForm μ fun i y => q i (u • y) := by
  have := isFiniteMeasure_variation μ
  have ht := isTuple_unitTest hq ⟨0, hm⟩
  have hc : Continuous fun z : Fin m → Space => tupleInt q fun i => u • z i := ht.continuous_tupleInt.comp (by fun_prop)
  rw [configForm_eq, VectorMeasure.integral_map (measurable_dilate u) ht.continuous_tupleInt.aestronglyMeasurable
    (Integrable.of_bound hc.aestronglyMeasurable _ (Filter.Eventually.of_forall fun z => ht.abs_tupleInt_le _)), configForm_eq]
  simp only [tupleInt_dilate hu]
  change ∫ᵛ z, (u ^ 3) • tupleInt (fun i y => q i (u • y)) z ∂•μ = _
  rw [VectorMeasure.integral_fun_smul, smul_eq_mul]

end Phi44Eps.Proofs.KernelEvolution
