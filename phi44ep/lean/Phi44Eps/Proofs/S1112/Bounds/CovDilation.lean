module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Phi44Eps.Proofs.S1112.Bounds.ShiftDilation
import Phi44Eps.Proofs.S1112.Bounds.TraceDilation
import Phi44Eps.Proofs.S1112.Bounds.VertexDilation
import Phi44Eps.Proofs.S10.Compare.Profile
import Phi44Eps.Proofs.S10.Compare.Laws
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# Scaling of the covariance forcing

Paper lines 4494–4499. The shift factor has scaling degree zero; the
trace and the mass-corrected covariance forcing have degree `α`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

private theorem dirac_zero_map {X : Type*} [MeasurableSpace X] [Zero X] {f : X → X} (hf : Measurable f) (h0 : f 0 = 0) :
    (VectorMeasure.dirac 0 (1 : ℝ)).map f = VectorMeasure.dirac 0 1 := by
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.map_apply _ hf hA]
  by_cases h : (0 : X) ∈ A
  · rw [VectorMeasure.dirac_apply_of_mem (hf hA) (show (0 : X) ∈ f ⁻¹' A from by simpa only [mem_preimage, h0] using h), VectorMeasure.dirac_apply_of_mem hA h]
  · rw [VectorMeasure.dirac_apply_of_notMem (show (0 : X) ∉ f ⁻¹' A from by simpa only [mem_preimage, h0] using h), VectorMeasure.dirac_apply_of_notMem h]

private theorem signed_map_sub (P Q : SignedMeasure Space) (f : Space → Space) (hf : Measurable f) :
    (P - Q).map f = P.map f - Q.map f := by
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.map_apply _ hf hA, sub_apply, sub_apply, VectorMeasure.map_apply _ hf hA, VectorMeasure.map_apply _ hf hA]

@[expose] public noncomputable def cutoffShiftFactor (ε r : ℝ) : SignedMeasure Space := VectorMeasure.dirac 0 1 + massShift ε r • shiftedCov ε r

private theorem shiftFactor_dilate {ε r : ℝ} (hr : 0 < r) (hP : shiftedCov ε r = r ^ alphaExp ε • (shiftedCov ε 1).map (fun x => r • x)) :
    cutoffShiftFactor ε r = (cutoffShiftFactor ε 1).map (fun x => r • x) := by
  unfold cutoffShiftFactor
  rw [massShift_scale ε hr, hP, VectorMeasure.map_add, VectorMeasure.map_smul, dirac_zero_map (by fun_prop) (smul_zero r), smul_smul, Real.rpow_neg hr.le]
  have h : r ^ alphaExp ε ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  congr 1
  congr 1
  field_simp

private theorem conv_dilate (r c d : ℝ) (P Q : SignedMeasure Space) :
    signedConv (c • P.map (fun x => r • x)) (d • Q.map (fun x => r • x)) = (c * d) • (signedConv P Q).map (fun x => r • x) := by
  rw [Compare.conv_smul_left, Compare.conv_smul_right, ← LatticeOps.map_signedConv (by fun_prop) (fun x y => smul_add r x y), smul_smul]

public theorem covForcing_scale {ε r : ℝ} (hr : 0 < r) (hR : vertexDefect ε r = r ^ (4 * alphaExp ε - ε) • (vertexDefect ε 1).map (fun z i => r • z i))
    (hP : shiftedCov ε r = r ^ alphaExp ε • (shiftedCov ε 1).map (fun x => r • x))
    (hα : 0 ≤ alphaExp ε * cutMass ε r) (hα1 : 0 ≤ alphaExp ε * cutMass ε 1)
    (hden : signedConv (shiftedCov ε 1) (shiftedCov ε 1) univ ≠ 0) :
    covForcing ε r = r ^ alphaExp ε • (covForcing ε 1).map (fun x => r • x) := by
  let c := r ^ alphaExp ε
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hm : Measurable (fun x : Space => r • x) := by fun_prop
  have ht : signedPairTrace ε r (vertexDefect ε r) = c • (signedPairTrace ε 1 (vertexDefect ε 1)).map (fun x => r • x) := by
    rw [hR, signedPairTrace_dilate ε hr _ _ hα hα1]
    rw [show 4 * alphaExp ε - ε - alphaExp ε - 3 = alphaExp ε by unfold alphaExp; ring]
  have hf := shiftFactor_dilate hr hP
  have hV : vertexTrace ε r = c • (vertexTrace ε 1).map (fun x => r • x) := by
    change signedConv (signedConv (cutoffShiftFactor ε r) (cutoffShiftFactor ε r)) (signedPairTrace ε r (vertexDefect ε r)) = c • (signedConv (signedConv (cutoffShiftFactor ε 1) (cutoffShiftFactor ε 1)) (signedPairTrace ε 1 (vertexDefect ε 1))).map _
    rw [hf, ht, ← LatticeOps.map_signedConv hm (fun x y => smul_add r x y), Compare.conv_smul_right, ← LatticeOps.map_signedConv hm (fun x y => smul_add r x y)]
  have hD : signedConv (shiftedCov ε r) (shiftedCov ε r) = (c * c) • (signedConv (shiftedCov ε 1) (shiftedCov ε 1)).map (fun x => r • x) := by
    rw [hP, conv_dilate]
  have hw : massFactor ε r = c⁻¹ * massFactor ε 1 := by
    rw [massFactor, massFactor, hV, hD, smul_apply, smul_apply, VectorMeasure.map_apply _ hm MeasurableSet.univ, VectorMeasure.map_apply _ hm MeasurableSet.univ, preimage_univ]
    change (c * vertexTrace ε 1 univ) / (c * c * signedConv (shiftedCov ε 1) (shiftedCov ε 1) univ) = _
    field_simp
  rw [covForcing, hV, hw, hD, smul_smul, show c⁻¹ * massFactor ε 1 * (c * c) = c * massFactor ε 1 by field_simp]
  rw [show (c * massFactor ε 1) • (signedConv (shiftedCov ε 1) (shiftedCov ε 1)).map (fun x => r • x) = c • (massFactor ε 1 • (signedConv (shiftedCov ε 1) (shiftedCov ε 1)).map (fun x => r • x)) from (smul_smul _ _ _).symm]
  change _ = c • (covForcing ε 1).map _
  rw [covForcing, signed_map_sub _ _ _ hm, VectorMeasure.map_smul]
  apply VectorMeasure.ext
  intro A hA
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring

public theorem covForcing_even {ε r : ℝ} (hP : (shiftedCov ε r).map (fun x => -x) = shiftedCov ε r)
    (hR : (vertexDefect ε r).map (fun z => -z) = vertexDefect ε r) (hα : 0 ≤ alphaExp ε * cutMass ε r) :
    (covForcing ε r).map (fun x => -x) = covForcing ε r := by
  have hf : (cutoffShiftFactor ε r).map (fun x => -x) = cutoffShiftFactor ε r := by
    rw [cutoffShiftFactor, VectorMeasure.map_add, VectorMeasure.map_smul, dirac_zero_map measurable_neg (neg_zero), hP]
  have ht := signedPairTrace_even hα _ hR
  have hv : (vertexTrace ε r).map (fun x => -x) = vertexTrace ε r := Compare.even_conv (Compare.even_conv hf hf) ht
  rw [covForcing, signed_map_sub _ _ _ measurable_neg, VectorMeasure.map_smul, hv, Compare.even_conv hP hP]

end Phi44Eps.Proofs.Bounds
