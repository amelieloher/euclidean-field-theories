module

public import SigmaModel.Proofs.Obs.FreeStep.Grid

/-! Complex block amplitudes for `FreeStep` (L813, L829–L836, L6683–L6693).
Tilted Parseval bounds the whole numerator sum on a fixed strip. -/

public section

open scoped Matrix

namespace SigmaModel.FreeStep

variable {g : StepGrid} {A : ℕ → ℝ}

/-- The weight symbol at a fine momentum. -/
@[expose] noncomputable def amplitude (g : StepGrid) (p : Fin 2 → ℂ) : ℂ :=
  Bg.blockAmplitude g.block (fun x => g.weight x) p

/-- The product with the analytically continued adjoint, as at L813. -/
@[expose] noncomputable def amplitudeProduct (g : StepGrid) (p : Fin 2 → ℂ) : ℂ :=
  amplitude g p * amplitude g (-p)

theorem wave_tilt_norm {p : Fin 2 → ℂ} {b : ℝ} (hp : ∀ i, |(p i).im| ≤ b)
    (x : Lattice) : ‖Bg.latticeWave p x‖ ≤ Real.exp (b * latticeSize x) := by
  unfold Bg.latticeWave latticeSize
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub, one_mul, Complex.im_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Complex.mul_im, Complex.intCast_im, Complex.intCast_re, mul_zero, zero_add]
  calc
    -((p i).im * (x i : ℝ)) ≤ |(p i).im * (x i : ℝ)| := neg_le_abs _
    _ = |(p i).im| * |(x i : ℝ)| := abs_mul _ _
    _ ≤ b * |(x i : ℝ)| := mul_le_mul_of_nonneg_right (hp i) (abs_nonneg _)

private theorem block_wave_bound (hg : g.IsLawful) {p : Fin 2 → ℂ}
    (hp : ∀ i, |(p i).im| ≤ 1 / 16) (x : g.block) :
    ‖Bg.latticeWave (Bg.aliasMomentum g.mat p 0) x‖ ≤ Real.exp 1 := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have h := wave_tilt_norm (alias_im_bound hg 0 hp) x.val
  have hx (i : Fin 2) : |(x.val i : ℝ)| ≤ 2 * (g.side : ℝ) := by
    exact_mod_cast ObsGrid.site_coord_abs_le hg x.property i
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hx' : latticeSize x ≤ 4 * (g.side : ℝ) := by
    simp only [latticeSize, Fin.sum_univ_two]
    linarith only [hx 0, hx 1]
  calc
    _ ≤ (2 * (1 / 16) / (g.side : ℝ)) * (4 * (g.side : ℝ)) :=
      mul_le_mul_of_nonneg_left hx' (by positivity)
    _ ≤ _ := by field_simp; norm_num

theorem block_amplitude_bound (hg : g.IsRegular A) {p : Fin 2 → ℂ}
    (hp : ∀ i, |(p i).im| ≤ 1 / 16) (a : Lattice) :
    ‖amplitude g (Bg.aliasMomentum g.mat p a)‖ ≤ Real.exp 1 := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
  unfold amplitude Bg.blockAmplitude
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x : g.block, g.weight x * Real.exp 1 := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hg x)]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hg x)
      refine (wave_tilt_norm (alias_im_bound hg.lawful a hp) x.val).trans (Real.exp_le_exp.mpr ?_)
      have hx (i : Fin 2) : |(x.val i : ℝ)| ≤ 2 * (g.side : ℝ) := by
        exact_mod_cast ObsGrid.site_coord_abs_le hg.lawful x.property i
      unfold latticeSize
      rw [Fin.sum_univ_two, div_mul_eq_mul_div, div_le_iff₀ hs]
      linarith only [hx 0, hx 1]
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_coe_sort g.block, weight_sum hg, one_mul]

private theorem alias_conj (hg : g.IsLawful) (p : Fin 2 → ℂ) (a : Lattice) :
    (fun i => (starRingEnd ℂ) (Bg.aliasMomentum g.mat p a i)) =
      Bg.aliasMomentum g.mat (fun i => (starRingEnd ℂ) (p i)) a := by
  rw [alias_eq hg, alias_eq hg]
  funext i
  fin_cases i <;> simp [map_ofNat]

private theorem amplitude_neg (p : Fin 2 → ℂ) :
    amplitude g (-p) = (starRingEnd ℂ)
      (amplitude g (fun i => (starRingEnd ℂ) (p i))) := by
  simp only [amplitude, Bg.blockAmplitude, Bg.latticeWave, Pi.neg_apply, map_sum, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_intCast,
    Complex.conj_conj, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem amplitudeProduct_real (p : Fin 2 → ℝ) :
    amplitudeProduct g (realMomentum p) = (‖amplitude g (realMomentum p)‖ ^ 2 : ℝ) := by
  simp only [amplitudeProduct, amplitude_neg (realMomentum p), realMomentum, Complex.conj_ofReal]
  simpa only [Complex.ofReal_pow, realMomentum] using
    Complex.mul_conj' (amplitude g (realMomentum p))

theorem sum_amplitude_sq (hg : g.IsRegular A) {D : Finset Lattice}
    (hD : Bg.IsDigitSet g.matᵀ D) {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| ≤ 1 / 16) :
    ∑ a : D, ‖amplitude g (Bg.aliasMomentum g.mat p a)‖ ^ 2 ≤
      Real.exp 1 ^ 2 * max (A 0) 0 := by
  have hN : g.block.card = g.side ^ 2 := by
    rw [(Bg.GridDigits.proof g.mat (grid_det_ne hg.lawful)).2 g.block (block_digits hg.lawful),
      grid_det hg.lawful]
    simp
  have hpv := ((Bg.BlockFourier.proof g.mat g.block D (grid_det_ne hg.lawful)
    (block_digits hg.lawful) hD).2.2 p).2.2.1 (fun x => (g.weight x : ℂ))
  unfold amplitude Bg.blockAmplitude
  rw [hpv]
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
  calc
    _ ≤ (g.block.card : ℝ) * ∑ x : g.block, g.weight x ^ 2 * Real.exp 1 ^ 2 := by
      gcongr with x
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      gcongr
      exact block_wave_bound hg.lawful hp x
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_coe_sort g.block (fun x => g.weight x ^ 2), hN, Nat.cast_pow]
      have h := mul_le_mul_of_nonneg_right ((weight_sq_sum hg).trans
        (div_le_div_of_nonneg_right (le_max_left (A 0) 0) (sq_nonneg (g.side : ℝ))))
        (sq_nonneg (Real.exp 1))
      convert mul_le_mul_of_nonneg_left h (sq_nonneg (g.side : ℝ)) using 1
      field_simp

theorem sum_amplitudeProduct_norm (hg : g.IsRegular A) {D : Finset Lattice}
    (hD : Bg.IsDigitSet g.matᵀ D) {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| ≤ 1 / 16) :
    ∑ a : D, ‖amplitudeProduct g (Bg.aliasMomentum g.mat p a)‖ ≤
      Real.exp 1 ^ 2 * max (A 0) 0 := by
  let p' := fun i => (starRingEnd ℂ) (p i)
  have hp' (i : Fin 2) : |(p' i).im| ≤ 1 / 16 := by simpa [p'] using hp i
  calc
    _ ≤ ∑ a : D, (‖amplitude g (Bg.aliasMomentum g.mat p a)‖ ^ 2 +
        ‖amplitude g (Bg.aliasMomentum g.mat p' a)‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro a _
      rw [amplitudeProduct, norm_mul, amplitude_neg]
      have he := alias_conj hg.lawful p a
      rw [he, Complex.norm_conj]
      nlinarith only [sq_nonneg (‖amplitude g (Bg.aliasMomentum g.mat p a)‖ -
        ‖amplitude g (Bg.aliasMomentum g.mat p' a)‖)]
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith only [sum_amplitude_sq hg hD hp, sum_amplitude_sq hg hD hp']

theorem amplitude_differentiable (g : StepGrid) : Differentiable ℂ (amplitude g) := by
  unfold amplitude Bg.blockAmplitude Bg.latticeWave
  fun_prop

end SigmaModel.FreeStep
