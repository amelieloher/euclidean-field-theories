module

public import YMFlow.M1.Proofs.Covariance.Integ
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02

/-!
# Covariance: the energy of the approximants `Y S_n g`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow MeasureTheory Filter
open scoped Matrix ComplexOrder Topology

theorem sfun_nonneg (k : Dir → ℝ) : 0 ≤ sfun k := by
  unfold sfun
  linarith [Lib.Misc.hsq_le k]

theorem sfun_le_one (k : Dir → ℝ) : sfun k ≤ 1 := by
  unfold sfun
  linarith [Lib.Misc.hsq_nonneg k]

theorem sfun_lt_one {k : Dir → ℝ} (hk : hsq k ≠ 0) : sfun k < 1 := by
  unfold sfun
  linarith [hsq_pos hk]

theorem continuous_sfun : Continuous sfun := by
  unfold sfun
  exact continuous_const.sub (continuous_hsq.div_const _)

theorem pow_sub_sq_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {n n' : ℕ} (h : n ≤ n') :
    (s ^ n' - s ^ n) ^ 2 ≤ (s ^ n) ^ 2 := by
  have h1 : s ^ n' ≤ s ^ n := pow_le_pow_of_le_one hs0 hs1 h
  have h2 : 0 ≤ s ^ n' := pow_nonneg hs0 _
  nlinarith

section Approx

variable {Y : Kern} {R κ : ℝ}

theorem fourier_fn (hL : Facts.Fourier.L1Stmt) (g : Link ℤ →₀ ℝ) (n : ℕ) (k : Dir → ℝ)
    (hk : hsq k ≠ 0) :
    fourierField ⇑(actF ycK (Sn g n)) k =
      ((1 - sfun k ^ n : ℝ) : ℂ) • (piK k *ᵥ fourierField ⇑g k) := by
  have := fourier_Y (hL := hL) (H := Sn g n) (g := g) (k := k) hk (w := 1 - ((sfun k : ℝ) : ℂ) ^ n)
    (fourier_Sn hL g k n)
  rw [this]
  push_cast
  rfl

theorem fourier_fn_diff (hL : Facts.Fourier.L1Stmt) (g : Link ℤ →₀ ℝ) (n n' : ℕ) (k : Dir → ℝ)
    (hk : hsq k ≠ 0) :
    fourierField ⇑(actF ycK (Sn g n - Sn g n')) k =
      ((sfun k ^ n' - sfun k ^ n : ℝ) : ℂ) • (piK k *ᵥ fourierField ⇑g k) := by
  have h1 : (hsq k : ℂ) • fourierField ⇑(Sn g n - Sn g n') k =
      (((sfun k ^ n' - sfun k ^ n : ℝ) : ℂ)) • fourierField ⇑g k := by
    rw [Finsupp.coe_sub, (@Lib.Torus.fourierField_sub _ _ (summable_finsupp _) (summable_finsupp _)), smul_sub,
      fourier_Sn hL, fourier_Sn hL, ← sub_smul]
    congr 1
    push_cast
    ring
  exact fourier_Y (hL := hL) hk h1

theorem fn_pair_le (hL : Facts.Fourier.L1Stmt) (hLap : Facts.LaplacianStmt) (hκ : 0 ≤ κ)
    (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k)) (hY : Lib.Torus.RowB Y R) (g : Link ℤ →₀ ℝ) (n : ℕ) :
    fourierPair Y.transInv ⇑(actF ycK (Sn g n)) ⇑(actF ycK (Sn g n)) ≤
      fourierPair Y.transInv ⇑g ⇑g := by
  refine pair_le hκ hG hLap hY _ g (fun k => 1 - sfun k ^ n) (fun k => ?_) (fun k hk => ?_)
  · have h0 : 0 ≤ sfun k ^ n := pow_nonneg (sfun_nonneg k) _
    have h1 : sfun k ^ n ≤ 1 := pow_le_one₀ (sfun_nonneg k) (sfun_le_one k)
    nlinarith
  · exact fourier_fn hL g n k hk

theorem diff_pair_le (hL : Facts.Fourier.L1Stmt) (hLap : Facts.LaplacianStmt) (hκ : 0 ≤ κ)
    (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k)) (hY : Lib.Torus.RowB Y R) (g : Link ℤ →₀ ℝ)
    {n n' : ℕ} (h : n ≤ n') :
    fourierPair Y.transInv ⇑(actF ycK (Sn g n - Sn g n')) ⇑(actF ycK (Sn g n - Sn g n')) ≤
      ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, (sfun k ^ n) ^ 2 * (Fq Y ⇑g k).re := by
  rw [fourierPair_eq hκ hG hLap]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hE := integrable_re hκ hG hLap hY g
  have hmeas : Measurable fun k : Dir → ℝ => (sfun k ^ n) ^ 2 :=
    ((continuous_sfun.pow n).pow 2).measurable
  have hint : Integrable (fun k => (sfun k ^ n) ^ 2 * (Fq Y ⇑g k).re) (volume.restrict kbox) := by
    refine hE.mono' (hmeas.aestronglyMeasurable.mul hE.aestronglyMeasurable) ?_
    filter_upwards [ae_good hκ hG hLap ⇑g] with k hk
    have h0 : 0 ≤ sfun k ^ n := pow_nonneg (sfun_nonneg k) _
    have h1 : sfun k ^ n ≤ 1 := pow_le_one₀ (sfun_nonneg k) (sfun_le_one k)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hk.2.1)]
    have h2 : (sfun k ^ n) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h2) hk.2.1]
  refine integral_mono_of_nonneg ?_ hint ?_
  · filter_upwards [ae_good hκ hG hLap (⇑(actF ycK (Sn g n - Sn g n')))] with k hk using hk.2.1
  · filter_upwards [Fq_mul hκ hG hLap ⇑(actF ycK (Sn g n - Sn g n')) ⇑g
      (fun k => sfun k ^ n' - sfun k ^ n) (fun k hk => fourier_fn_diff hL g n n' k hk),
      ae_good hκ hG hLap ⇑g] with k hk hk'
    rw [hk]
    exact mul_le_mul_of_nonneg_right (pow_sub_sq_le (sfun_nonneg k) (sfun_le_one k) h) hk'.2.1

theorem diff_small (hL : Facts.Fourier.L1Stmt) (hLap : Facts.LaplacianStmt) (hκ : 0 ≤ κ)
    (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k)) (hY : Lib.Torus.RowB Y R) (g : Link ℤ →₀ ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n n' : ℕ, N ≤ n → n ≤ n' →
      fourierPair Y.transInv ⇑(actF ycK (Sn g n - Sn g n')) ⇑(actF ycK (Sn g n - Sn g n')) < ε := by
  have hE := integrable_re hκ hG hLap hY g
  have hlim := tendsto_integral_mul (μ := volume.restrict kbox) hE
    (by filter_upwards [ae_good hκ hG hLap ⇑g] with k hk using hk.2.1)
    (w := fun n k => sfun k ^ n) (fun n => (continuous_sfun.pow n).measurable)
    (fun n => Eventually.of_forall fun k => by
      rw [abs_of_nonneg (pow_nonneg (sfun_nonneg k) _)]
      exact pow_le_one₀ (sfun_nonneg k) (sfun_le_one k))
    (by
      filter_upwards [ae_good hκ hG hLap ⇑g, Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem (measurableSet_Icc
        (a := fun _ : Dir => -Real.pi) (b := fun _ : Dir => Real.pi))] with k hk hk0 hkb
      have hp := (hLap.2.2.2 k hkb hk0).1
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (sfun_nonneg k) (sfun_lt_one hp.ne'))
  have hlim' := hlim.const_mul (((2 * Real.pi) ^ 4)⁻¹)
  rw [mul_zero] at hlim'
  obtain ⟨N, hN⟩ := (hlim'.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  exact ⟨N, fun n n' hn hnn' => lt_of_le_of_lt (diff_pair_le hL hLap hκ hG hY g hnn') (hN n hn)⟩

end Approx

end YMFlow.M1.Covariance
