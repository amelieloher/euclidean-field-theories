module

public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Torus.PF1

/-!
# l.separatedtest, helper: the bound of `curl C curl*` on plaquettes of one orientation (13:406)

For a symbol `T` with the bound `Re⟨v, T(k)v⟩ ≤ C|h(k)|⁻²|v|²` (Lib `GoodSym`) and weights `w` on finitely many
points: `Σ_{y,y'} w_y w_y' curlCov (covKernel T) (y,pl) (y',pl) ≤ C Σ_y w_y²`. The Fourier transform of
`Σ_y w_y curl*1_{(y,pl)}` is `ψ(k) v(k)` with `ψ = Σ_y w_y e^{-ik·y}` and `|v(k)|² ≤ |h(k)|²`, and
`∫|ψ|² = (2π)⁴Σ_y w_y²`.
-/

public section

noncomputable section

open MeasureTheory Matrix

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow

private abbrev pl : {ij : Dir × Dir // ij.1 < ij.2} := plane12

/-- The vector `v(k)`, the Fourier transform of `curl* 1_p` at the plaquette `(0, pl)`. -/
private def vpl (k : Dir → ℝ) : Dir → ℂ := fourierField (curlTest ((0 : Pt ℤ), pl)) k

private theorem ff_translate (y : Pt ℤ) (k : Dir → ℝ) :
    fourierField (curlTest (y, pl)) k = star (ewave k y) • vpl k := by
  unfold vpl
  rw [Lib.Torus.ff_curlTest_eq, Lib.Torus.ff_curlTest_eq, Lib.OneStep.ewave_zero, star_one, one_smul]

/-- The index of the links of the plaquettes `(y, pl)`, `y ∈ Y`. -/
private def lk (Y : Finset (Pt ℤ)) (i : ↥Y × Fin 4) : Link ℤ := Plaq.links ((i.1 : Pt ℤ), pl) i.2

private def cf (Y : Finset (Pt ℤ)) (w : Pt ℤ → ℝ) (i : ↥Y × Fin 4) : ℝ := w i.1 * plaqSign i.2

private theorem sum_curlCov_eq (T : (Dir → ℝ) → Matrix Dir Dir ℂ) (Y : Finset (Pt ℤ)) (w : Pt ℤ → ℝ) :
    ∑ y ∈ Y, ∑ y' ∈ Y, w y * w y' * curlCov (covKernel T) (y, pl) (y', pl) =
      ∑ i, ∑ j, cf Y w i * cf Y w j * covKernel T (lk Y i) (lk Y j) := by
  have e1 : ∑ y ∈ Y, ∑ y' ∈ Y, w y * w y' * curlCov (covKernel T) (y, pl) (y', pl) =
      ∑ y : ↥Y, ∑ y' : ↥Y, w y * w y' * curlCov (covKernel T) ((y : Pt ℤ), pl) ((y' : Pt ℤ), pl) := by
    rw [← Finset.sum_coe_sort Y
      (fun y => ∑ y' ∈ Y, w y * w y' * curlCov (covKernel T) (y, pl) (y', pl))]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact (Finset.sum_coe_sort Y
      (fun y' => w y * w y' * curlCov (covKernel T) ((y : Pt ℤ), pl) (y', pl))).symm
  rw [e1]
  simp only [curlCov, cf, lk, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y' _ =>
      Finset.sum_congr rfl fun s' _ => ?_)
  ring

private theorem vv_eq (Y : Finset (Pt ℤ)) (w : Pt ℤ → ℝ) (k : Dir → ℝ) :
    Lib.SUChart.vv (lk Y) (cf Y w) k = (∑ y ∈ Y, (w y : ℂ) * star (ewave k y)) • vpl k := by
  have h1 : ∀ y : Pt ℤ, (w y : ℂ) • fourierField (curlTest (y, pl)) k =
      fun d => ∑ s : Fin 4, if (Plaq.links (y, pl) s).2 = d then
        ((w y * plaqSign s : ℝ) : ℂ) * star (ewave k (Plaq.links (y, pl) s).1) else 0 := by
    intro y
    rw [Lib.Torus.fourierField_curlTest]
    funext d
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (Plaq.links (y, pl) s).2 = d
    · rw [if_pos h, if_pos h.symm]; push_cast; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  have h2 : (∑ y ∈ Y, (w y : ℂ) * star (ewave k y)) • vpl k =
      ∑ y ∈ Y, (w y : ℂ) • fourierField (curlTest (y, pl)) k := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ff_translate, smul_smul]
  rw [h2]
  simp_rw [h1]
  funext d
  simp only [Finset.sum_apply, Lib.SUChart.vv, lk, cf, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort Y]

private theorem re_dot_smul (c : ℂ) (v : Dir → ℂ) :
    (star (c • v) ⬝ᵥ (c • v)).re = ‖c‖ ^ 2 * Lib.Resolvent.vsq v := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Lib.Resolvent.re_star_dot_self, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

private theorem vsq_vpl_le (k : Dir → ℝ) : Lib.Resolvent.vsq (vpl k) ≤ hsq k :=
  Lib.Torus.vsq_ff_curlTest_le _ k

private def psi (Y : Finset (Pt ℤ)) (w : Pt ℤ → ℝ) (k : Dir → ℝ) : ℂ := ∑ y ∈ Y, (w y : ℂ) * star (ewave k y)

private theorem continuous_psi (Y : Finset (Pt ℤ)) (w : Pt ℤ → ℝ) : Continuous (psi Y w) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_ewave y).star

private theorem norm_psi_sq (Y : Finset (Pt ℤ)) (w : Pt ℤ → ℝ) (k : Dir → ℝ) :
    ((‖psi Y w k‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ Y, ∑ y' ∈ Y, ((w y * w y' : ℝ) : ℂ) * ewave k (y - y') := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', psi, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star, Lib.SUChart.star_ewave,
    sub_eq_add_neg, ewave_add]
  push_cast
  ring

private theorem integral_norm_psi_sq (Y : Finset (Pt ℤ)) (w : Pt ℤ → ℝ) :
    ∫ k in kbox, ‖psi Y w k‖ ^ 2 = (2 * Real.pi) ^ 4 * ∑ y ∈ Y, w y ^ 2 := by
  have hint : ∀ y y' : Pt ℤ, Integrable (fun k => ((w y * w y' : ℝ) : ℂ) * ewave k (y - y'))
      (volume.restrict kbox) := by
    intro y y'
    exact ((continuous_const.mul (continuous_ewave _)).continuousOn).integrableOn_compact
      (by unfold kbox; exact isCompact_Icc)
  have h1 : ((∫ k in kbox, ‖psi Y w k‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ Y, ∑ y' ∈ Y, ((w y * w y' : ℝ) : ℂ) * ∫ k in kbox, ewave k (y - y') := by
    rw [← integral_complex_ofReal]
    simp_rw [norm_psi_sq]
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun y' _ => hint y y']
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun y' _ => hint y y']
    exact Finset.sum_congr rfl fun y' _ => integral_const_mul _ _
  have h2 : ∑ y ∈ Y, ∑ y' ∈ Y, ((w y * w y' : ℝ) : ℂ) * ∫ k in kbox, ewave k (y - y') =
      (((2 * Real.pi) ^ 4 * ∑ y ∈ Y, w y ^ 2 : ℝ) : ℂ) := by
    simp_rw [Lib.SUChart.integral_wave_box, sub_eq_zero, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [if_pos hy]; ring
  exact_mod_cast h1.trans h2

/-- **The bound of `curl C curl*`** on the plaquettes `(y, pl)`, `y ∈ Y` (13:406). -/
theorem curl_qform_le {Cq : ℝ} {T : (Dir → ℝ) → Matrix Dir Dir ℂ} (hT : Lib.SUChart.GoodSym Cq T)
    (hCq : 0 ≤ Cq) (Y : Finset (Pt ℤ)) (w : Pt ℤ → ℝ) :
    ∑ y ∈ Y, ∑ y' ∈ Y, w y * w y' * curlCov (covKernel T) (y, plane12) (y', plane12) ≤
      Cq * ∑ y ∈ Y, w y ^ 2 := by
  rw [sum_curlCov_eq, Lib.SUChart.qform_eq T hT.2.1,
    ← Lib.SUChart.integral_re_complex (Lib.SUChart.integrable_integrand T hT.2.1 _ _)]
  have hbd : Integrable (fun k => Cq * ‖psi Y w k‖ ^ 2) (volume.restrict kbox) :=
    ((continuous_const.mul ((continuous_psi Y w).norm.pow 2)).continuousOn).integrableOn_compact
      (by unfold kbox; exact isCompact_Icc)
  calc ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox,
        (star (Lib.SUChart.vv (lk Y) (cf Y w) k) ⬝ᵥ (T k *ᵥ Lib.SUChart.vv (lk Y) (cf Y w) k)).re
      ≤ ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, Cq * ‖psi Y w k‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae (Complex.reCLM.integrable_comp
          (Lib.SUChart.integrable_integrand T hT.2.1 _ _)) hbd ?_) (by positivity)
        filter_upwards [Lib.Misc.ae_ne_zero_kbox,
          ae_restrict_mem (by unfold kbox; exact measurableSet_Icc)] with k hk0 hk
        have hs := Lib.Misc.hsq_pos hk hk0
        refine (hT.2.2 k hk hk0 _).trans ?_
        rw [vv_eq, re_dot_smul]
        calc Cq * (hsq k)⁻¹ * (‖psi Y w k‖ ^ 2 * Lib.Resolvent.vsq (vpl k))
            ≤ Cq * (hsq k)⁻¹ * (‖psi Y w k‖ ^ 2 * hsq k) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (vsq_vpl_le k) (by positivity))
                (mul_nonneg hCq (inv_nonneg.2 hs.le))
          _ = Cq * ‖psi Y w k‖ ^ 2 := by field_simp
    _ = Cq * ∑ y ∈ Y, w y ^ 2 := by
        rw [integral_const_mul, integral_norm_psi_sq]
        field_simp

/-- The form of `curl C curl*` on the plaquettes `(y, pl)` is nonnegative. -/
theorem curl_qform_nonneg {Cq : ℝ} {T : (Dir → ℝ) → Matrix Dir Dir ℂ} (hT : Lib.SUChart.GoodSym Cq T)
    (Y : Finset (Pt ℤ)) (w : Pt ℤ → ℝ) :
    0 ≤ ∑ y ∈ Y, ∑ y' ∈ Y, w y * w y' * curlCov (covKernel T) (y, plane12) (y', plane12) := by
  rw [sum_curlCov_eq]
  exact Lib.SUChart.qform_nonneg hT _ _

end YMFlow.M456.Proofs.SeparatedTest
