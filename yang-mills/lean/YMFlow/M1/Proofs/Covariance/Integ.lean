module

public import YMFlow.M1.Proofs.Covariance.Energy
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: the Fourier integrals of the forms `C_m`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow MeasureTheory Filter
open scoped Matrix ComplexOrder Topology

/-- The integrand of `fourierPair Y f f`. -/
def Fq (Y : Kern) (A : Field ℤ ℝ) (k : Dir → ℝ) : ℂ :=
  star (fourierField A k) ⬝ᵥ (Y.transInv k *ᵥ fourierField A k)

theorem ae_good {Y : Kern} {κ : ℝ} (hκ : 0 ≤ κ) (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k))
    (hLap : Facts.LaplacianStmt) (A : Field ℤ ℝ) :
    ∀ᵐ k ∂(volume.restrict kbox), Fq Y A k = (((Fq Y A k).re : ℝ) : ℂ) ∧ 0 ≤ (Fq Y A k).re ∧
      (Fq Y A k).re ≤ κ * (hsq k)⁻¹ * nsq (fourierField A k) := by
  filter_upwards [Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem (measurableSet_Icc (a := fun _ : Dir => -Real.pi)
    (b := fun _ : Dir => Real.pi))] with k hk0 hkb
  have hk : hsq k ≠ 0 := (hLap.2.2.2 k hkb hk0).1.ne'
  exact good_apply hκ hk (hG k hk) (fourierField A k)

theorem fourierPair_eq {Y : Kern} {κ : ℝ} (hκ : 0 ≤ κ)
    (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k)) (hLap : Facts.LaplacianStmt)
    (A : Field ℤ ℝ) :
    fourierPair Y.transInv A A = ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, (Fq Y A k).re := by
  unfold fourierPair
  congr 1
  have h : ∫ k in kbox, Fq Y A k = ∫ k in kbox, (((Fq Y A k).re : ℝ) : ℂ) :=
    integral_congr_ae (by filter_upwards [ae_good hκ hG hLap A] with k hk using hk.1)
  show (∫ k in kbox, Fq Y A k).re = _
  rw [h, integral_complex_ofReal, Complex.ofReal_re]

theorem fourierPair_nonneg {Y : Kern} {κ : ℝ} (hκ : 0 ≤ κ)
    (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k)) (hLap : Facts.LaplacianStmt)
    (A : Field ℤ ℝ) : 0 ≤ fourierPair Y.transInv A A := by
  rw [fourierPair_eq hκ hG hLap]
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [ae_good hκ hG hLap A] with k hk using hk.2.1

/-- Multiples of `Π ĝ`. -/
theorem Fq_mul {Y : Kern} {κ : ℝ} (hκ : 0 ≤ κ) (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k))
    (hLap : Facts.LaplacianStmt) (A g : Field ℤ ℝ) (w : (Dir → ℝ) → ℝ)
    (hA : ∀ k, hsq k ≠ 0 → fourierField A k = (w k : ℂ) • (piK k *ᵥ fourierField g k)) :
    ∀ᵐ k ∂(volume.restrict kbox), (Fq Y A k).re = (w k) ^ 2 * (Fq Y g k).re := by
  filter_upwards [ae_good hκ hG hLap g, Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem (measurableSet_Icc
    (a := fun _ : Dir => -Real.pi) (b := fun _ : Dir => Real.pi))] with k hk hk0 hkb
  have hk' : hsq k ≠ 0 := (hLap.2.2.2 k hkb hk0).1.ne'
  have h1 : Fq Y A k = ((w k ^ 2 : ℝ) : ℂ) * Fq Y g k := by
    unfold Fq
    rw [hA k hk']
    exact good_mul hk' (hG k hk') _ _
  rw [h1, Complex.re_ofReal_mul]

theorem measurable_Fq {Y : Kern} {R : ℝ} (hY : Lib.Torus.RowB Y R) (g : Link ℤ →₀ ℝ) :
    Measurable (Fq Y ⇑g) := by
  unfold Fq
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.mul ?_ (Finset.measurable_sum _ fun j _ => ?_)
  · exact Complex.continuous_conj.measurable.comp (continuous_fourierField_finsupp g i).measurable
  · exact (measurable_transInv_entry hY i j).mul (continuous_fourierField_finsupp g j).measurable

theorem exists_nsq_bound (g : Link ℤ →₀ ℝ) :
    ∃ B : ℝ, ∀ k ∈ kbox, nsq (fourierField ⇑g k) ≤ B := by
  have hc : Continuous fun k : Dir → ℝ => nsq (fourierField ⇑g k) := by
    unfold nsq
    exact continuous_finsetSum _ fun i _ =>
      Complex.continuous_normSq.comp (continuous_fourierField_finsupp g i)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := fun _ : Dir => -Real.pi)
    (b := fun _ : Dir => Real.pi)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun k hk => ?_⟩
  have := hC k hk
  rwa [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)] at this

theorem integrable_re {Y : Kern} {R κ : ℝ} (hκ : 0 ≤ κ)
    (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k)) (hLap : Facts.LaplacianStmt)
    (hY : Lib.Torus.RowB Y R) (g : Link ℤ →₀ ℝ) :
    Integrable (fun k => (Fq Y ⇑g k).re) (volume.restrict kbox) := by
  obtain ⟨B, hB⟩ := exists_nsq_bound g
  have hint : Integrable (fun k => κ * B * (hsq k)⁻¹) (volume.restrict kbox) :=
    hLap.2.2.1.const_mul (κ * B)
  refine hint.mono' (Complex.measurable_re.comp (measurable_Fq hY g)).aestronglyMeasurable ?_
  filter_upwards [ae_good hκ hG hLap g, Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem (measurableSet_Icc
    (a := fun _ : Dir => -Real.pi) (b := fun _ : Dir => Real.pi))] with k hk hk0 hkb
  have hp := (hLap.2.2.2 k hkb hk0).1
  rw [Real.norm_eq_abs, abs_of_nonneg hk.2.1]
  refine hk.2.2.trans ?_
  have := hB k hkb
  calc κ * (hsq k)⁻¹ * nsq (fourierField ⇑g k) ≤ κ * (hsq k)⁻¹ * B :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hκ (inv_nonneg.2 hp.le))
    _ = κ * B * (hsq k)⁻¹ := by ring

theorem pair_le {Y : Kern} {R κ : ℝ} (hκ : 0 ≤ κ) (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k))
    (hLap : Facts.LaplacianStmt) (hY : Lib.Torus.RowB Y R) (A g : Link ℤ →₀ ℝ) (w : (Dir → ℝ) → ℝ)
    (hw : ∀ k, w k ^ 2 ≤ 1)
    (hA : ∀ k, hsq k ≠ 0 → fourierField ⇑A k = (w k : ℂ) • (piK k *ᵥ fourierField ⇑g k)) :
    fourierPair Y.transInv ⇑A ⇑A ≤ fourierPair Y.transInv ⇑g ⇑g := by
  rw [fourierPair_eq hκ hG hLap, fourierPair_eq hκ hG hLap]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg ?_ (integrable_re hκ hG hLap hY g) ?_
  · filter_upwards [ae_good hκ hG hLap ⇑A] with k hk using hk.2.1
  · filter_upwards [Fq_mul hκ hG hLap ⇑A ⇑g w hA, ae_good hκ hG hLap ⇑g] with k hk hk'
    rw [hk]
    calc w k ^ 2 * (Fq Y ⇑g k).re ≤ 1 * (Fq Y ⇑g k).re :=
          mul_le_mul_of_nonneg_right (hw k) hk'.2.1
      _ = _ := one_mul _

theorem tendsto_integral_mul {μ : Measure (Dir → ℝ)} {E : (Dir → ℝ) → ℝ} (hE : Integrable E μ)
    (hE0 : 0 ≤ᵐ[μ] E) {w : ℕ → (Dir → ℝ) → ℝ} (hm : ∀ n, Measurable (w n))
    (hb : ∀ n, ∀ᵐ k ∂μ, |w n k| ≤ 1) (hl : ∀ᵐ k ∂μ, Tendsto (fun n => w n k) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ k, (w n k) ^ 2 * E k ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n k => (w n k) ^ 2 * E k)
    (f := fun _ => (0 : ℝ)) (bound := E)
    (fun n => ((hm n).pow_const 2).aestronglyMeasurable.mul hE.aestronglyMeasurable) hE ?_ ?_
  · simpa using this
  · intro n
    filter_upwards [hb n, hE0] with k hk hk0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0, abs_of_nonneg (sq_nonneg _)]
    have : (w n k) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w n k), sq_abs (w n k)]
    have hk0' : 0 ≤ E k := hk0
    nlinarith [mul_nonneg (sub_nonneg.2 this) hk0']
  · filter_upwards [hl] with k hk
    simpa using ((hk.pow 2).mul_const (E k))

end YMFlow.M1.Covariance
