module

public import KPZ.Defs.Mollifier
public import KPZ.Proofs.Sec08.MomentKernels.Periodized
public import KPZ.Proofs.Sec08.MomentKernels.RowNorm
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.Convolution
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.Weight
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.Lattice

/-!
# Free heat bounds for the relative kernel

The maximum of the periodised heat density is at the origin. This follows by
splitting the free heat evolution at half time and applying Cauchy–Schwarz on
the cell, as used in Step 4 of the proof of Lemma 8.4.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private noncomputable def p (s : ℝ) (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel s x)

private theorem measurable_p (s : ℝ) : Measurable (p s) :=
  ENNReal.measurable_ofReal.comp
    (resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id))

/-- The nonnegative free density on the period cell. -/
@[expose] public noncomputable def moments_cellHeat (l : ℝ≥0∞) (s : ℝ) (x : Plane) : ℝ≥0∞ :=
  moments_periodizeENN l (fun y => ENNReal.ofReal (heatKernel s y)) x

public theorem moments_cellHeat_ofReal {l : ℝ≥0∞} (hl : 4 ≤ l) {s : ℝ}
    (hs : 0 < s) (x : Plane) :
    moments_cellHeat l s x = ENNReal.ofReal (periodize l (heatKernel s) x) := by
  refine (moments_periodizeENN_ofReal l (resolvent_heatKernel_nonneg hs.le) ?_).symm
  have he : 2 * (s / 2) = s := by ring
  simpa only [he] using (resolvent_shifted_heat_bounds hl (by positivity : 0 < s / 2) x).1

private theorem moments_cellHeat_correlation {l : ℝ≥0∞} (hl : 0 < l) {s : ℝ}
    (hs : 0 < s) (x y : Plane) :
    (∫⁻ z in cell l, moments_cellHeat l s (z - x) * moments_cellHeat l s (z - y)) =
      moments_cellHeat l (2 * s) (y - x) := by
  let f (z : Plane) := p s (z - x)
  let g (z : Plane) := p s (z - y)
  have hf : Measurable f := (measurable_p s).comp (measurable_id.sub_const _)
  have hg : Measurable g := (measurable_p s).comp (measurable_id.sub_const _)
  have he (a z : Plane) :
      moments_cellHeat l s (z - a) = moments_periodizeENN l (fun w => p s (w - a)) z := by
    unfold moments_cellHeat moments_periodizeENN
    exact tsum_congr fun β => congrArg (p s) (by abel)
  simp_rw [he]
  change (∫⁻ z in cell l, moments_periodizeENN l f z * moments_periodizeENN l g z) = _
  rw [moments_lintegral_periodize_mul hl hf hg]
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  unfold moments_periodizeENN
  simp_rw [← ENNReal.tsum_mul_left]
  have hfg (β : lattice l) : Measurable (fun z : Plane => f z * g (z + β)) :=
    hf.mul (hg.comp (measurable_id.add_const (β : Plane)))
  rw [lintegral_tsum (fun β => (hfg β).aemeasurable)]
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg β.1)
      right_inv := fun β => Subtype.ext (neg_neg β.1) }
  change _ = ∑' β : lattice l, p (2 * s) (y - x + β)
  rw [← e.tsum_eq (fun β => p (2 * s) (y - x + β))]
  apply tsum_congr
  intro β
  conv_lhs => rw [← lintegral_add_right_eq_self (μ := volume) _ x]
  have hpt (z : Plane) : f (z + x) * g (z + x + β) =
      ENNReal.ofReal (heatKernel s z * heatKernel s (z - (y - x - β))) := by
    change p s (z + x - x) * p s (z + x + β - y) = _
    rw [add_sub_cancel_right, show z + x + β - y = z - (y - x - β) by abel,
      ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hs.le _)]
    rfl
  simp_rw [hpt, resolvent_heatKernel_difference hs]
  rfl

public theorem moments_cellHeat_max {l : ℝ≥0∞} (hl : 0 < l) {s : ℝ} (hs : 0 < s) (x : Plane) :
    moments_cellHeat l s x ≤ moments_cellHeat l s 0 := by
  let f (y : Plane) := moments_cellHeat l (s / 2) y
  let g (y : Plane) := moments_cellHeat l (s / 2) (y - x)
  have hf : Measurable f := moments_periodizeENN_measurable l (measurable_p _)
  have hg : Measurable g := hf.comp (measurable_id.sub_const _)
  have he : 2 * (s / 2) = s := by ring
  have hx := moments_cellHeat_correlation hl (by positivity : 0 < s / 2) 0 x
  have h0 := moments_cellHeat_correlation hl (by positivity : 0 < s / 2) 0 0
  have hy := moments_cellHeat_correlation hl (by positivity : 0 < s / 2) x x
  simp only [he, sub_zero, sub_self] at hx h0 hy
  rw [← hx]
  have hpp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (cell l)) hpp hf.aemeasurable hg.aemeasurable
  simp only [f, g, Pi.mul_apply, ENNReal.rpow_two, pow_two, h0, hy] at h
  refine h.trans_eq ?_
  rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

public theorem moments_free_rowMass {l : ℝ≥0∞} (hl : 0 < l) {s : ℝ} (hs : 0 < s) (x : Plane) :
    (∫⁻ y in cell l, moments_cellHeat l s (y - x)) = 1 := by
  change (∫⁻ y in cell l, ∑' β : lattice l, p s (y - x + β)) = 1
  simp_rw [show ∀ y (β : lattice l), y - x + β = y + β - x by intros; abel]
  have hm : Measurable (fun y => p s (y - x)) :=
    (measurable_p s).comp (measurable_id.sub_const x)
  rw [KPZ.lintegral_cell_tsum_translate hl hm]
  exact (lintegral_add_right_eq_self (μ := volume) (p s) (-x)).trans (resolvent_lintegral_heatKernel hs)

public theorem moments_free_rowL2 {l : ℝ≥0∞} (hl : 0 < l) {s : ℝ} (hs : 0 < s) (x : Plane) :
    moments_rowL2 (volume.restrict (cell l)) (fun y => moments_cellHeat l s (y - x)) =
      moments_cellHeat l (2 * s) 0 ^ (1 / 2 : ℝ) := by
  rw [moments_rowL2]
  simp_rw [pow_two, moments_cellHeat_correlation hl hs x x, sub_self]

public theorem moments_convolution_min {l : ℝ≥0∞} (hl : 4 ≤ l) (η : Mollifier) {d s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hdl : ENNReal.ofReal d ≤ l) (x : Plane) :
    (∫⁻ y, ENNReal.ofReal (heatKernel (2 * s) y) *
      ENNReal.ofReal (periodize l (rescale d η.autocorr) (x + y))) ≤
      ENNReal.ofReal (min (rescale d η.autocorr 0) (periodize l (heatKernel (2 * s)) 0)) := by
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 4).trans_le hl
  rw [ENNReal.ofReal_min]
  apply le_min
  · have h := resolvent_periodized_convolution_le η hl hd hs hdl x
    exact h.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · rw [resolvent_periodized_convolution η hl hd hs]
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (rescale d η.autocorr y) *
          ENNReal.ofReal (periodize l (heatKernel (2 * s)) 0) := by
        apply lintegral_mono
        intro y
        have h := moments_cellHeat_max hl₀ (by positivity : 0 < 2 * s) (x - y)
        simp only [moments_cellHeat_ofReal hl (by positivity : 0 < 2 * s)] at h
        exact mul_le_mul' le_rfl h
      _ = _ := by
        rw [lintegral_mul_const _ (resolvent_continuous_rescale_autocorr η d).measurable.ennreal_ofReal,
          resolvent_lintegral_rescale_autocorr η hd, one_mul]

public theorem moments_free_rowNorm_bound {l : ℝ≥0∞} (hl : 4 ≤ l) {s : ℝ} (hs : 0 < s)
    (ht : s ≤ 4) {T : ℝ} (hsT : s ≤ T) (x : Plane) :
    moments_rowNorm (volume.restrict (cell l)) (ENNReal.ofReal (Real.sqrt T))
      (fun y => moments_cellHeat l (2 * s) (y - x)) ≤
      ENNReal.ofReal (5 * Real.sqrt T / Real.sqrt s) := by
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 4).trans_le hl
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hroot₂ : Real.sqrt s ≤ 2 := by
    have h := Real.sqrt_le_sqrt ht
    rwa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hprod : s ≤ Real.pi * (2 * s) := calc
    s ≤ 2 * s := by linarith
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hpi
  have hP : periodize l (heatKernel (2 * (2 * s))) 0 ≤ (3 / Real.sqrt s) ^ 2 := by
    refine (resolvent_shifted_heat_bounds hl (by positivity : 0 < 2 * s) 0).2.trans ?_
    have h₁ : 1 / (4 * Real.pi * (2 * s)) ≤ 1 / s := by
      apply one_div_le_one_div_of_le hs
      calc
        s ≤ Real.pi * (2 * s) := hprod
        _ ≤ _ := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)
    have h₂ : 1 / Real.sqrt (Real.pi * (2 * s)) ≤ 1 / Real.sqrt s :=
      one_div_le_one_div_of_le hroot (Real.sqrt_le_sqrt hprod)
    have h₃ : 1 / Real.sqrt s ≤ 2 / s := by
      apply (div_le_div_iff₀ hroot hs).mpr
      rw [one_mul]
      calc
        s = (Real.sqrt s) ^ 2 := (Real.sq_sqrt hs.le).symm
        _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hroot₂ hroot.le
    have h₄ : (1 : ℝ) ≤ 4 / s := (le_div_iff₀ hs).mpr (by simpa only [one_mul] using ht)
    calc
      _ ≤ 1 / s + 2 / s + 4 / s := add_le_add (add_le_add h₁ (h₂.trans h₃)) h₄
      _ = 7 / s := by ring
      _ ≤ _ := by
        rw [div_pow, Real.sq_sqrt hs.le]
        exact div_le_div_of_nonneg_right (by norm_num) hs.le
  have hL : moments_cellHeat l (2 * (2 * s)) 0 ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (3 / Real.sqrt s) := by
    rw [moments_cellHeat_ofReal hl (by positivity)]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hP) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ 3 / Real.sqrt s), ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul]
    norm_num
  rw [moments_rowNorm, moments_free_rowMass hl₀ (by positivity), moments_free_rowL2 hl₀ (by positivity)]
  refine (add_le_add_right (mul_le_mul' le_rfl hL) 1).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh : Real.sqrt s ≤ Real.sqrt T := Real.sqrt_le_sqrt hsT
  exact (le_div_iff₀ hroot).mpr (by field_simp; linarith)

end KPZ
