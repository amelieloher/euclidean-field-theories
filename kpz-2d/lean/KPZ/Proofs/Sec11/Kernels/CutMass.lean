module

public import KPZ.Proofs.Sec11.Kernels.CutGeometry
public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-! The exact logarithmic identity at a single cut and the removal tail. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.KernelEstimates

variable {Cw : ℝ} {η : Mollifier}

private def singleTimes (s u t : ℝ) : Fin 3 → ℝ := ![s, u, t]

public noncomputable def cutDefect (W : KernelScale Cw) (η : Mollifier)
    (s u t : ℝ) (x y : Plane) (ω : W.Ω) : ℝ :=
  twoEndedHeight η W.d W.v W.ξ (W.T * s) (W.T * t) (W.radius η • x) (W.radius η • y) ω -
    Real.log (cutMass η W.d W.v W.ξ (singleTimes (W.T * s) (W.T * u) (W.T * t))
      (W.radius η • x) (W.radius η • y) ω).toReal

public theorem cutDefect_tail (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : KernelScale Cw) (s u t : ℝ),
      W.T * s + 2 ≤ W.T * u → W.T * u + 2 ≤ W.T * t → ∀ (x y : Plane) (z : ℝ),
      0 ≤ z → W.P {ω | z < |cutDefect W η s u t x y ω|} ≤ ENNReal.ofReal (C * Real.exp (-z)) := by
  obtain ⟨C, hC, h⟩ := cutsJoins_partBounds η Cw hCw
  refine ⟨C, hC, fun W s u t hsu hut x y z hz => ?_⟩
  have hr (j : Fin 2) :
      singleTimes (W.T * s) (W.T * u) (W.T * t) j.castSucc + 2 ≤
        singleTimes (W.T * s) (W.T * u) (W.T * t) j.succ := by
    fin_cases j
    · exact hsu
    · exact hut
  have hh := (h W.d W.v W.window.toWindow W.side W.side_ge (cutoff_le_side W) W.Ω W.P
    W.ξ W.white 1 le_rfl _ hr (W.radius η • x) (W.radius η • y)).2 z hz
  have h₀ : singleTimes (W.T * s) (W.T * u) (W.T * t) 0 = W.T * s := rfl
  have h₂ : singleTimes (W.T * s) (W.T * u) (W.T * t) (Fin.last (1 + 1)) = W.T * t := rfl
  simpa only [Nat.cast_one, mul_one, div_one, cutDefect, h₀, h₂] using hh

private theorem mass_lintegral (W : KernelScale Cw) {s u t : ℝ}
    (hs : s < u) (ht : u < t) (x y : Plane) (ω : W.Ω) :
    cutMass η W.d W.v W.ξ (singleTimes s u t) x y ω =
      ∫⁻ z : Plane, ENNReal.ofReal (Real.exp
          (freeHeight η W.d W.v W.ξ s u x z ω + freeHeight η W.d W.v W.ξ u t z y ω) /
        heatKernel (t - s) (y - x)) := by
  let g := fun z : Plane => ENNReal.ofReal (Real.exp
          (freeHeight η W.d W.v W.ξ s u x z ω + freeHeight η W.d W.v W.ξ u t z y ω) /
        heatKernel (t - s) (y - x))
  have hs' := sub_pos.2 hs
  have ht' := sub_pos.2 ht
  have hd := sub_pos.2 (hs.trans ht)
  let e := MeasurableEquiv.funUnique (Fin 1) Plane
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) Plane
  change _ = ∫⁻ z, g z
  rw [← he.lintegral_comp_emb e.measurableEmbedding g]
  unfold cutMass
  apply lintegral_congr
  intro z
  have hsnoc : (Fin.snoc z y : Fin 2 → Plane) 1 = y := by simp [Fin.snoc]
  have hb : bridgeCutDensity (singleTimes s u t) x y z =
      heatKernel (u - s) (z 0 - x) * heatKernel (t - u) (y - z 0) /
        heatKernel (t - s) (y - x) := by
    unfold bridgeCutDensity
    simp [Fin.prod_univ_two, cutPositions, singleTimes, hsnoc]
  rw [hb]
  have hp := KPZ.Foundations.HeightHeat.kernel_pos hs' (z 0 - x)
  have hq := KPZ.Foundations.HeightHeat.kernel_pos ht' (y - z 0)
  have hr := KPZ.Foundations.HeightHeat.kernel_pos hd (y - x)
  have hprod :
      (∏ j : Fin 2, ENNReal.ofReal (Real.exp
        (twoEndedHeight η W.d W.v W.ξ (singleTimes s u t j.castSucc)
          (singleTimes s u t j.succ) (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) ω))) =
      ENNReal.ofReal (Real.exp (twoEndedHeight η W.d W.v W.ξ s u x (z 0) ω)) *
        ENNReal.ofReal (Real.exp (twoEndedHeight η W.d W.v W.ξ u t (z 0) y ω)) := by
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  change _ = g (z 0)
  unfold g freeHeight
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hp, Real.exp_log hq]
  congr 1
  ring

public theorem cut_identity (W : KernelScale Cw) {s u t : ℝ}
    (hT : 0 < W.T) (hs : s < u) (ht : u < t) (x y : Plane) (ω : W.Ω)
    (hi : Integrable (fun z => Real.exp (W.size η W.T *
        (W.landscape η s u x z ω + W.landscape η u t z y ω))))
    (hj : 0 < ∫ z, Real.exp (W.size η W.T *
        (W.landscape η s u x z ω + W.landscape η u t z y ω))) :
    W.landscape η s t x y ω = cutDefect W η s u t x y ω / W.size η W.T +
      Real.log (W.radius η ^ 2 * ∫ z, Real.exp (W.size η W.T *
        (W.landscape η s u x z ω + W.landscape η u t z y ω))) / W.size η W.T := by
  let r := W.radius η
  let A := W.size η W.T
  let v := velocity η W.d W.v W.Pp W.ξp
  let H := heatKernel (W.T * t - W.T * s) (r • y - r • x)
  let J := ∫ z, Real.exp (A * (W.landscape η s u x z ω + W.landscape η u t z y ω))
  let C := Real.exp (v * (W.T * (t - s))) / H
  let F := fun z => Real.exp (A * (W.landscape η s u x z ω + W.landscape η u t z y ω))
  have hr := radius_pos W η hT
  have hA := size_pos W η W.T
  have hH : 0 < H := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.2 (mul_lt_mul_of_pos_left
    (hs.trans ht) hT)) _
  have hC : 0 < C := div_pos (Real.exp_pos _) hH
  have hfun (z : Plane) :
      Real.exp (freeHeight η W.d W.v W.ξ (W.T * s) (W.T * u) (r • x) z ω +
        freeHeight η W.d W.v W.ξ (W.T * u) (W.T * t) z (r • y) ω) / H =
      C * F (r⁻¹ • z) := by
    unfold F C
    simp only [KernelScale.landscape, smul_smul]
    rw [show W.radius η * r⁻¹ = 1 from mul_inv_cancel₀ hr.ne', one_smul]
    have hsplit : A * ((freeHeight η W.d W.v W.ξ (W.T * s) (W.T * u) (r • x) z ω -
          v * (W.T * (u - s))) / A +
        (freeHeight η W.d W.v W.ξ (W.T * u) (W.T * t) z (r • y) ω -
          v * (W.T * (t - u))) / A) =
        freeHeight η W.d W.v W.ξ (W.T * s) (W.T * u) (r • x) z ω +
          freeHeight η W.d W.v W.ξ (W.T * u) (W.T * t) z (r • y) ω -
          v * (W.T * (t - s)) := by
      field_simp [show A ≠ 0 from hA.ne']
      ring
    change _ = (Real.exp _ / H) * Real.exp
      (A * ((_ - v * (W.T * (u - s))) / A + (_ - v * (W.T * (t - u))) / A))
    rw [hsplit, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  have hi' : Integrable (fun z => C * F (r⁻¹ • z)) :=
    ((integrable_comp_smul_iff volume F (inv_ne_zero hr.ne')).2 hi).const_mul C
  have hJ : (∫ z, C * F (r⁻¹ • z)) = C * (r ^ 2 * J) := by
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F hr.le,
      show Module.finrank ℝ Plane = 2 by simp [Plane]]
    rfl
  have hcm : (cutMass η W.d W.v W.ξ (singleTimes (W.T * s) (W.T * u) (W.T * t))
      (r • x) (r • y) ω).toReal = C * (r ^ 2 * J) := by
    rw [mass_lintegral W (mul_lt_mul_of_pos_left hs hT) (mul_lt_mul_of_pos_left ht hT)]
    change (∫⁻ z, ENNReal.ofReal (_ / H)).toReal = _
    simp_rw [hfun]
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun z =>
      mul_nonneg hC.le (Real.exp_nonneg _)), hJ, ENNReal.toReal_ofReal (by positivity)]
  unfold cutDefect
  rw [hcm, Real.log_mul hC.ne' (by positivity), Real.log_div (Real.exp_pos _).ne' hH.ne',
    Real.log_exp]
  change ((twoEndedHeight η W.d W.v W.ξ _ _ _ _ ω + Real.log H) - v * (W.T * (t - s))) / A =
    (twoEndedHeight η W.d W.v W.ξ _ _ _ _ ω -
      (v * (W.T * (t - s)) - Real.log H + Real.log (r ^ 2 * J))) / A +
        Real.log (r ^ 2 * J) / A
  ring

end KPZ.KernelEstimates
