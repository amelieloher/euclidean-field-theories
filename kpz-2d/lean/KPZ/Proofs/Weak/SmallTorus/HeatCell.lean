module

public import KPZ.Defs.Mollifier
public import KPZ.Proofs.Sec08.MomentKernels.HeatCell
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.Convolution
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Weak.SmallTorus.HeatBounds
import KPZ.Proofs.Weak.SmallTorus.Convolution

/-!
# Free heat bounds for the relative kernel

Copy of the last two lemmas of `lean/KPZ/Proofs/Sec08/MomentKernels/HeatCell.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SmallTorus

public theorem moments_convolution_min {l : ℝ≥0∞} (hl : 1 ≤ l) (η : Mollifier) {d s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hdl : ENNReal.ofReal d ≤ l) (x : Plane) :
    (∫⁻ y, ENNReal.ofReal (heatKernel (2 * s) y) *
      ENNReal.ofReal (periodize l (rescale d η.autocorr) (x + y))) ≤
      ENNReal.ofReal (min (rescale d η.autocorr 0) (periodize l (heatKernel (2 * s)) 0)) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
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

public theorem moments_free_rowNorm_bound {l : ℝ≥0∞} (hl : 1 ≤ l) {s : ℝ} (hs : 0 < s)
    (ht : s ≤ 4) {T : ℝ} (hsT : s ≤ T) (x : Plane) :
    moments_rowNorm (volume.restrict (cell l)) (ENNReal.ofReal (Real.sqrt T))
      (fun y => moments_cellHeat l (2 * s) (y - x)) ≤
      ENNReal.ofReal (5 * Real.sqrt T / Real.sqrt s) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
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

end KPZ.SmallTorus
