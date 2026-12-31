module

public import KPZ.Statements.SHF.JunctionKernel
import KPZ.Proofs.SHF.Junction.KernelRemainder
import KPZ.Proofs.SHF.Junction.KernelMargin
import KPZ.Proofs.Sec08.MomentKernels.SpatialIntegral
import KPZ.Proofs.Sec08.MomentKernels.Relative
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.Lattice

/-!
# Lemma 3.2 of the SHF paper (`l.kernel`)

Proof of `KPZ.SHF.KernelDiff.Stmt` (`paper-shf/sections/03-junction.tex`, Section 3.2). The paper
changes the unit to `√a`; here the argument runs at the time `a` itself, with `λ = μ/a`:
* the margin (e.margin) is `junction_margin`, with `c = (1 + log(1/a))/(4π)`;
* `v Υ ≤ 5√a / c` is `junction_row_sup`;
* Duhamel's formula (e.duhamel) and the bound on the time spent together (Step 6 of the proof of
  Lemma 4.3 of paper 2, `moments_spatial_log_integral`) give the row norm of the difference,
  `junction_remainder_row`;
* the bound for the kernels of the plane (last sentence of the lemma): the sum of squares of
  nonnegative terms is at most the square of the sum.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF

private theorem tsum_sq_le_sq_tsum {ι : Type*} (f : ι → ℝ≥0∞) :
    (∑' i, f i ^ 2) ≤ (∑' i, f i) ^ 2 := by
  calc (∑' i, f i ^ 2) = ∑' i, f i * f i := by simp_rw [sq]
    _ ≤ ∑' i, f i * ∑' j, f j :=
        ENNReal.tsum_le_tsum fun i => mul_le_mul_right (ENNReal.le_tsum i) _
    _ = (∑' i, f i) ^ 2 := by rw [ENNReal.tsum_mul_right, sq]

private theorem unweight {a μ Y : ℝ} (ha : 0 < a) {R : ℝ≥0∞}
    (h : ENNReal.ofReal (Real.sqrt a * Real.exp (-μ)) * R ≤ ENNReal.ofReal (Real.sqrt a * Y)) :
    R ≤ ENNReal.ofReal (Real.exp μ * Y) := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hk : ENNReal.ofReal (Real.exp μ / Real.sqrt a) *
      ENNReal.ofReal (Real.sqrt a * Real.exp (-μ)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    rw [Real.exp_neg]
    field_simp
  calc R = ENNReal.ofReal (Real.exp μ / Real.sqrt a) *
        (ENNReal.ofReal (Real.sqrt a * Real.exp (-μ)) * R) := by rw [← mul_assoc, hk, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp μ / Real.sqrt a) * ENNReal.ofReal (Real.sqrt a * Y) :=
        mul_le_mul_right h _
    _ = ENNReal.ofReal (Real.exp μ * Y) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- **Lemma 3.2 (`l.kernel`)** of the SHF paper. -/
public theorem kernelDiff : KernelDiff.Stmt := by
  intro η V' hV
  obtain ⟨B, hB, hspatial⟩ := moments_spatial_log_integral η
  set μ := junctionMu η V' with hμ
  have hμ1 : 1 < μ := by
    rw [hμ, junctionMu]
    apply Real.one_lt_exp_iff.2
    have := junctionBSConst_nonneg η
    have := Real.pi_pos
    nlinarith
  have hsμ : 1 < Real.sqrt μ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hμ1
  let c₀ := (Real.sqrt μ)⁻¹
  let C := 4 * Real.pi * (5 * B * Real.exp μ)
  refine ⟨c₀, C, inv_pos.2 (zero_lt_one.trans hsμ), inv_lt_one_of_one_lt₀ hsμ, by positivity, ?_⟩
  intro d v hw l hl a ha ha1 hda α x δ
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hl4 : (4 : ℝ≥0∞) ≤ l := (by norm_num : (4 : ℝ≥0∞) ≤ 8).trans hl
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 4).trans_le hl4
  have hsa : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1
  have hd1 : d ≤ 1 := by
    have h1 : (Real.sqrt μ)⁻¹ * Real.sqrt a ≤ 1 * 1 :=
      mul_le_mul (inv_le_one_of_one_le₀ hsμ.le) hsa (Real.sqrt_nonneg a) zero_le_one
    rw [mul_one] at h1
    exact hda.le.trans h1
  have hdl : ENNReal.ofReal d ≤ l := by
    refine le_trans ?_ ((by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl)
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hd1
  obtain ⟨hcv, hmarg⟩ := junction_margin η hV hw hl4 ha ha1 hda
  set L := Real.log (1 / a) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨ha, ha1⟩)
  set c := (1 + L) / (4 * Real.pi) with hcdef
  have hc : 0 < c := by positivity
  have hlam : 0 ≤ μ / a := by positivity
  obtain ⟨U, hU, hvU⟩ := junction_row_sup η hd hv hl4 hdl α hlam hc hcv ha
    (ha1.trans (by norm_num)) hmarg
  have hrem := junction_remainder_row η hd hv.le hl4 hdl α (μ / a) a U hU ha le_rfl x
  have hS := hspatial hl4 hd hdl hlam ha (ha1.trans (by norm_num)) x α
  set ℓ := logProfile d l a x with hℓ
  have hℓ1 : 1 ≤ ℓ := le_add_of_nonneg_right (le_max_left _ _)
  let D (y : Plane) := ∑' β : lattice l, (relativeKernel η d v l α a x (y + β) -
    ENNReal.ofReal (heatKernel (2 * a) (y + β - x - a • α)))
  let ν : Measure Plane := volume.restrict (cell l)
  set R := moments_rowNorm ν (ENNReal.ofReal (Real.sqrt a)) D with hRdef
  have hRb : R ≤ ENNReal.ofReal (C * ℓ / (1 + L)) := by
    have h1 : moments_rowScale (μ / a) a * R ≤
        ENNReal.ofReal (5 * Real.sqrt a / c) * ENNReal.ofReal (B * ℓ) :=
      hrem.trans (mul_le_mul' hvU hS)
    rw [← ENNReal.ofReal_mul (by positivity), moments_rowScale,
      show -(μ / a) * a = -μ by field_simp] at h1
    have h2 : ENNReal.ofReal (Real.sqrt a * Real.exp (-μ)) * R ≤
        ENNReal.ofReal (Real.sqrt a * (5 * B * ℓ / c)) := by
      refine h1.trans_eq (congrArg _ ?_); ring
    refine (unweight ha h2).trans_eq (congrArg _ ?_)
    rw [hcdef]; field_simp; ring
  have hδm : Measurable δ := by
    have hk : Measurable (fun y => relativeKernel η d v l α a x y) :=
      (moments_relativeKernel_measurable η (v := v) hd hl₀ α).comp
        (f := fun y : Plane => ((a, (x, y)) : ℝ × (Plane × Plane)))
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hp : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel (2 * a) (y - x - a • α))) :=
      (resolvent_measurable_heatKernel.comp (measurable_const.prodMk
        ((measurable_id.sub_const _).sub_const _))).ennreal_ofReal
    exact hk.sub hp
  have hDδ (y : Plane) : D y = ∑' β : lattice l, δ (y + β) := rfl
  -- the L² bound on the cell
  have hL2 : (∫⁻ y in cell l, D y ^ 2) ≤
      ENNReal.ofReal ((C * ℓ / (Real.sqrt a * (1 + L))) ^ 2) := by
    have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
    have hh : ENNReal.ofReal (Real.sqrt a) * moments_rowL2 ν D ≤ ENNReal.ofReal (C * ℓ / (1 + L)) :=
      le_add_self.trans hRb
    have hL2' : moments_rowL2 ν D ≤ ENNReal.ofReal (C * ℓ / (Real.sqrt a * (1 + L))) := by
      have hh' := mul_le_mul_right hh (ENNReal.ofReal (Real.sqrt a))⁻¹
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top,
        one_mul, ← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_mul (by positivity)] at hh'
      refine hh'.trans_eq (congrArg _ ?_)
      field_simp
    change (∫⁻ y, D y ^ (2 : ℕ) ∂ν) ≤ _
    rw [← moments_rowL2_sq, ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' hL2' _
  refine ⟨hL2, ?_, ?_⟩
  · rw [← lintegral_cell_tsum_translate hl₀ hδm]
    exact le_self_add.trans hRb
  · rw [← lintegral_cell_tsum_translate hl₀ (hδm.pow_const 2)]
    refine le_trans (lintegral_mono fun y => ?_) hL2
    exact tsum_sq_le_sq_tsum (fun β : lattice l => δ (y + β))

end KPZ.SHF
