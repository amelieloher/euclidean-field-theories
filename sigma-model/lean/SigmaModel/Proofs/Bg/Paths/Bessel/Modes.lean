module

public import SigmaModel.Statements.Bg.Paths.BesselLocal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Cutoff Fourier modes for the Bessel maps

The mode normalization and decay estimates serve the periodic norm in L8245–L8249
and its comparison with the planar norm in L522 and L8308–L8313.
-/

public section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

namespace SigmaModel.Bg.Bessel

abbrev Mode := Fin 2 → ℤ

@[expose] noncomputable def modeVector (k : Mode) : Amb 2 :=
  WithLp.toLp 2 fun j => (k j : ℝ)

@[expose] noncomputable def frequency (L : ℝ) (k : Mode) : Amb 2 :=
  L⁻¹ • modeVector k

theorem norm_modeVector_sq (k : Mode) : ‖modeVector k‖ ^ 2 = modeSq k :=
  EuclideanSpace.real_norm_sq_eq _

theorem frequency_sub (L : ℝ) (k l : Mode) :
    frequency L (k - l) = frequency L k - frequency L l := by
  have h : modeVector (k - l) = modeVector k - modeVector l := by
    ext i
    simp [modeVector]
  rw [frequency, h, smul_sub]
  rfl

theorem frequency_neg (L : ℝ) (k : Mode) : frequency L (-k) = -frequency L k := by
  have h : modeVector (-k) = -modeVector k := by ext j; simp [modeVector]
  simp [frequency, h]

theorem negativeWeight_pos (s : ℝ) (k : Mode) : 0 < negativeWeight s k := by
  rw [negativeWeight, ← norm_modeVector_sq]
  positivity

theorem cutoffMode_apply (a : Amb 2) (L : ℝ) (k : Mode)
    (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ) (x : Amb 2) :
    cutoffSquareMode a L k χ hc x = χ x * squareMode a L k x := rfl

theorem squareMode_eq_exp (a : Amb 2) (L : ℝ) (k : Mode) (x : Amb 2) :
    squareMode a L k x =
      Complex.exp ((↑(2 * Real.pi * inner ℝ (x - a) (frequency L k))) * Complex.I) := by
  have h : inner ℝ (x - a) (modeVector k) = ∑ j, (k j : ℝ) * (x j - a j) := by
    simp [PiLp.inner_apply, modeVector, RCLike.inner_apply]
  rw [squareMode, frequency, real_inner_smul_right, h]
  congr 1
  rw [mul_comm Complex.I]
  push_cast
  ring

theorem fourier_cutoffMode (a : Amb 2) (L : ℝ) (k : Mode)
    (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ) (ξ : Amb 2) :
    𝓕 (cutoffSquareMode a L k χ hc) ξ = squareMode a L k 0 * 𝓕 χ (ξ - frequency L k) := by
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [cutoffMode_apply, squareMode_eq_exp, zero_sub, inner_neg_left,
    inner_sub_left, inner_sub_right]
  rw [mul_comm (χ x)]
  simp only [← mul_assoc]
  apply congrArg (fun z : ℂ => z * χ x)
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_squareMode (a : Amb 2) (L : ℝ) (k : Mode) (x : Amb 2) :
    ‖squareMode a L k x‖ = 1 := by
  rw [squareMode_eq_exp, Complex.norm_exp]
  simp

/-- The polynomial weight used to bound the absolute value of the Fourier kernels. -/
@[expose] noncomputable def decay (x : Amb 2) : ℝ := (1 + ‖x‖) ^ (-(4 : ℝ))

theorem decay_nonneg (x : Amb 2) : 0 ≤ decay x := by
  unfold decay
  positivity

@[simp] theorem decay_neg (x : Amb 2) : decay (-x) = decay x := by simp [decay]

theorem integrable_decay : Integrable decay (volume : Measure (Amb 2)) := by
  apply integrable_one_add_norm
  change (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < 4
  norm_num

theorem schwartz_decay (f : 𝓢(Amb 2, ℂ)) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1 + ‖x‖) ^ r * ‖f x‖ ≤ C := by
  obtain ⟨m, hm⟩ := exists_nat_ge r
  refine ⟨2 ^ m * (Finset.Iic (m, 0)).sup (fun i => SchwartzMap.seminorm ℝ i.1 i.2) f,
    mul_nonneg (by positivity) (apply_nonneg _ _), fun x => ?_⟩
  calc
    _ ≤ (1 + ‖x‖) ^ m * ‖f x‖ := by
      rw [← Real.rpow_natCast]
      gcongr
      linarith [norm_nonneg x]
    _ ≤ _ := by
      simpa only [norm_iteratedFDeriv_zero] using
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, 0)) le_rfl le_rfl f x


private theorem one_add_norm_sq_add_le (x y : Amb 2) :
    1 + ‖x + y‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
  have h : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    gcongr
    exact norm_add_le _ _
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]

private theorem one_add_norm_sq_smul_le (c : ℝ) (x : Amb 2) :
    1 + ‖c • x‖ ^ 2 ≤ max 1 (c ^ 2) * (1 + ‖x‖ ^ 2) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_add, mul_one]
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

private theorem weight_ratio (L s : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k (x : Amb 2),
      (1 + ‖x‖ ^ 2) ^ (s / 2) * negativeWeight s k ≤
        C * (1 + ‖x - frequency L k‖) ^ |s| := by
  let M : ℝ := 2 * max 1 ((L⁻¹) ^ 2) * max 1 (L ^ 2)
  have hM : 0 < M := by
    dsimp [M]
    exact mul_pos (mul_pos zero_lt_two (zero_lt_one.trans_le (le_max_left ..)))
      (zero_lt_one.trans_le (le_max_left ..))
  refine ⟨M ^ (|s| / 2), by positivity, fun k x => ?_⟩
  let d := x - frequency L k
  have hp : 0 < 1 + modeSq k := by rw [← norm_modeVector_sq]; positivity
  have hx : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hf : 1 + ‖frequency L k‖ ^ 2 ≤ max 1 ((L⁻¹) ^ 2) * (1 + modeSq k) := by
    rw [← norm_modeVector_sq]
    exact one_add_norm_sq_smul_le _ _
  have hg : 1 + modeSq k ≤ max 1 (L ^ 2) * (1 + ‖frequency L k‖ ^ 2) := by
    have h : L • frequency L k = modeVector k := by
      simp [frequency, smul_smul, hL.ne']
    rw [← norm_modeVector_sq, ← h]
    exact one_add_norm_sq_smul_le _ _
  have hd : 1 + ‖d‖ ^ 2 ≤ (1 + ‖d‖) ^ 2 := by nlinarith [norm_nonneg d]
  have hfor : (1 + ‖x‖ ^ 2) / (1 + modeSq k) ≤ M * (1 + ‖d‖) ^ 2 := by
    apply (div_le_iff₀ hp).2
    calc
      _ ≤ 2 * (1 + ‖d‖ ^ 2) * (1 + ‖frequency L k‖ ^ 2) := by
        simpa [d] using one_add_norm_sq_add_le d (frequency L k)
      _ ≤ 2 * (1 + ‖d‖) ^ 2 * (max 1 ((L⁻¹) ^ 2) * (1 + modeSq k)) := by gcongr
      _ ≤ _ := by
        dsimp [M]
        have hb := le_max_left (1 : ℝ) (L ^ 2)
        nlinarith only [mul_le_mul_of_nonneg_right hb
          (show 0 ≤ 2 * (1 + ‖d‖) ^ 2 * (max 1 ((L⁻¹) ^ 2) * (1 + modeSq k)) by positivity)]
  have hback : (1 + modeSq k) / (1 + ‖x‖ ^ 2) ≤ M * (1 + ‖d‖) ^ 2 := by
    apply (div_le_iff₀ hx).2
    calc
      _ ≤ max 1 (L ^ 2) * (1 + ‖frequency L k‖ ^ 2) := hg
      _ ≤ max 1 (L ^ 2) * (2 * (1 + ‖x‖ ^ 2) * (1 + ‖d‖ ^ 2)) := by
        gcongr
        have he : x + -d = frequency L k := by simp [d]
        simpa only [he, norm_neg] using one_add_norm_sq_add_le x (-d)
      _ ≤ max 1 (L ^ 2) * (2 * (1 + ‖x‖ ^ 2) * (1 + ‖d‖) ^ 2) := by gcongr
      _ ≤ _ := by
        dsimp [M]
        have hb := le_max_left (1 : ℝ) ((L⁻¹) ^ 2)
        nlinarith only [mul_le_mul_of_nonneg_right hb
          (show 0 ≤ max 1 (L ^ 2) * (2 * (1 + ‖x‖ ^ 2) * (1 + ‖d‖) ^ 2) by positivity)]
  have hpow (v : ℝ) (hv : 0 ≤ v) (h : v ≤ M * (1 + ‖d‖) ^ 2) :
      v ^ (|s| / 2) ≤ M ^ (|s| / 2) * (1 + ‖d‖) ^ |s| := by
    refine (Real.rpow_le_rpow hv h (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rcases le_total 0 s with hs | hs
  · rw [negativeWeight, show -s / 2 = -(s / 2) by ring, Real.rpow_neg hp.le,
      ← div_eq_mul_inv, ← Real.div_rpow hx.le hp.le]
    simpa [abs_of_nonneg hs, d] using hpow _ (by positivity) hfor
  · rw [negativeWeight, show s / 2 = -(-s / 2) by ring, Real.rpow_neg hx.le, mul_comm,
      ← div_eq_mul_inv, ← Real.div_rpow hp.le hx.le]
    simpa [abs_of_nonpos hs, d] using hpow _ (by positivity) hback

/-- The Bessel-weighted Fourier transforms of the cutoff modes have a shared
integrable majorant centred at the mode frequencies. -/
theorem weighted_mode_decay (a : Amb 2) (L s : ℝ) (hL : 0 < L)
    (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x,
      (1 + ‖x‖ ^ 2) ^ (s / 2) * negativeWeight s k *
          ‖𝓕 (cutoffSquareMode a L k χ hc) x‖ ≤ C * decay (x - frequency L k) := by
  obtain ⟨C, hC, h⟩ := weight_ratio L s hL
  obtain ⟨D, hD, hd⟩ := schwartz_decay (𝓕 χ) (|s| + 4)
  refine ⟨C * D, mul_nonneg hC hD, fun k x => ?_⟩
  rw [fourier_cutoffMode, norm_mul, norm_squareMode, one_mul]
  let y := x - frequency L k
  calc
    _ ≤ C * (1 + ‖y‖) ^ |s| * ‖𝓕 χ y‖ := mul_le_mul_of_nonneg_right (h k x) (norm_nonneg _)
    _ = C * ((1 + ‖y‖) ^ (|s| + 4) * ‖𝓕 χ y‖) * decay y := by
      unfold decay
      rw [mul_assoc C, mul_assoc C, mul_right_comm ((1 + ‖y‖) ^ (|s| + 4)),
        ← Real.rpow_add (by positivity)]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd y) hC)
      (decay_nonneg y)


private noncomputable def intDecay (m : ℤ) : ℝ := (1 + |(m : ℝ)|) ^ (-(2 : ℝ))

private theorem summable_intDecay : Summable intDecay := by
  apply Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with m hm
  rw [intDecay, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (by exact_mod_cast hm))
    (le_add_of_nonneg_left zero_le_one) (by norm_num)

theorem summable_decay_frequency (L : ℝ) (hL : 0 < L) :
    Summable fun k : Mode => decay (frequency L k) := by
  let c := max 1 L
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left ..)
  have hnorm (k : Mode) : ‖modeVector k‖ = L * ‖frequency L k‖ := by
    rw [frequency, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
      ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  have hprod : Summable fun k : Mode => intDecay (k 0) * intDecay (k 1) := by
    change Summable ((fun z : ℤ × ℤ => intDecay z.1 * intDecay z.2) ∘ finTwoArrowEquiv ℤ)
    apply (finTwoArrowEquiv ℤ).summable_iff.mpr
    have hh : Summable fun j => ‖intDecay j‖ :=
      summable_intDecay.congr fun j => (Real.norm_of_nonneg (by unfold intDecay; positivity)).symm
    exact summable_mul_of_summable_norm hh hh
  refine (hprod.mul_left (c ^ (4 : ℝ))).of_nonneg_of_le (fun _ => decay_nonneg _) ?_
  intro k
  have hb (j : Fin 2) : 1 + |(k j : ℝ)| ≤ c * (1 + ‖frequency L k‖) := by
    calc
      _ ≤ 1 + ‖modeVector k‖ := by
        gcongr
        exact PiLp.norm_apply_le (modeVector k) j
      _ = 1 + L * ‖frequency L k‖ := by rw [hnorm]
      _ ≤ c * (1 + ‖frequency L k‖) := by
        rw [mul_add, mul_one]
        exact add_le_add (le_max_left ..)
          (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have hi (j : Fin 2) :
      (c * (1 + ‖frequency L k‖)) ^ (-(2 : ℝ)) ≤ intDecay (k j) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (hb j) (by norm_num)
  have hm := mul_le_mul (hi 0) (hi 1) (by positivity) (by unfold intDecay; positivity)
  rw [← Real.rpow_add (by positivity), show -(2 : ℝ) + -2 = -4 by norm_num,
    Real.mul_rpow hc.le (by positivity)] at hm
  -- Multiply out the common factor from the two one-dimensional comparisons.
  have hcancel := mul_le_mul_of_nonneg_left hm (show 0 ≤ c ^ (4 : ℝ) by positivity)
  rw [← mul_assoc, ← Real.rpow_add hc, show (4 : ℝ) + -4 = 0 by norm_num,
    Real.rpow_zero, one_mul] at hcancel
  exact hcancel

theorem finite_decay_sum_bound (L : ℝ) (hL : 0 < L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (I : Finset Mode) (x : Amb 2),
      ∑ k ∈ I, decay (x - frequency L k) ≤ A := by
  let c : ℝ := 1 + 2 * L⁻¹
  let f := fun k : Mode => decay (frequency L k)
  have hf := summable_decay_frequency L hL
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c ^ (4 : ℝ) * ∑' k, f k, mul_nonneg (by positivity) (tsum_nonneg
    fun _ => decay_nonneg _), fun I x => ?_⟩
  let m : Mode := fun j => ⌊L * x j⌋
  have hb (j : Fin 2) : ‖(x - frequency L m) j‖ ≤ L⁻¹ := by
    change |x j - L⁻¹ * (m j : ℝ)| ≤ L⁻¹
    have h : x j - L⁻¹ * (m j : ℝ) = L⁻¹ * (L * x j - (m j : ℝ)) := by
      field_simp
    rw [h, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL.le)]
    have h₀ : 0 ≤ L * x j - (m j : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h₁ : L * x j - (m j : ℝ) ≤ 1 := (Int.fract_lt_one (L * x j)).le
    rw [abs_of_nonneg h₀]
    simpa using mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hL.le)
  have hm : ‖x - frequency L m‖ ≤ 2 * L⁻¹ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h₀ : ‖(x - frequency L m) 0‖ ^ 2 ≤ (L⁻¹) ^ 2 := by gcongr; exact hb 0
    have h₁ : ‖(x - frequency L m) 1‖ ^ 2 ≤ (L⁻¹) ^ 2 := by gcongr; exact hb 1
    nlinarith
  have hmajor (k : Mode) : decay (x - frequency L k) ≤ c ^ (4 : ℝ) * f (k - m) := by
    have h : 1 + ‖frequency L (k - m)‖ ≤ c * (1 + ‖x - frequency L k‖) := by
      rw [frequency_sub]
      have he : frequency L k - frequency L m =
          (x - frequency L m) - (x - frequency L k) := by abel
      rw [he]
      have ht := norm_sub_le (x - frequency L m) (x - frequency L k)
      dsimp [c]
      nlinarith [mul_nonneg (show 0 ≤ 2 * L⁻¹ by positivity)
        (norm_nonneg (x - frequency L k))]
    have ht := Real.rpow_le_rpow_of_nonpos (by positivity) h
      (by norm_num : -(4 : ℝ) ≤ 0)
    rw [Real.mul_rpow hc.le (by positivity)] at ht
    have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ c ^ (4 : ℝ) by positivity)
    rw [← mul_assoc, ← Real.rpow_add hc, show (4 : ℝ) + -4 = 0 by norm_num,
      Real.rpow_zero, one_mul] at ht'
    exact ht'
  calc
    _ ≤ ∑ k ∈ I, c ^ (4 : ℝ) * f (k - m) := Finset.sum_le_sum fun k _ => hmajor k
    _ = c ^ (4 : ℝ) * ∑ k ∈ I, f (k - m) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have hs := (Equiv.subRight m).summable_iff.mpr hf
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hs.sum_le_tsum I fun k _ => decay_nonneg _).trans_eq
        ((Equiv.subRight m).tsum_eq f)

end SigmaModel.Bg.Bessel

