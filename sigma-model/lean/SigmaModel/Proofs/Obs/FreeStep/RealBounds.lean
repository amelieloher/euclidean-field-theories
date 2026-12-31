module

public import SigmaModel.Proofs.Obs.FreeStep.CoarseBounds

/-! Real ellipticity and the fourth-order remainder for `FreeStep` (L845–L847, L6690–L6695). -/

public section

open scoped Matrix

namespace SigmaModel.FreeStep

private theorem norm_sq_le_sum_sq (p : Fin 2 → ℝ) : ‖p‖ ^ 2 ≤ ∑ i, p i ^ 2 := by
  have hs : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h : ‖p‖ ≤ Real.sqrt (∑ i, p i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hs)

private theorem norm_cube {p : Fin 2 → ℝ} (hp : ∀ i, |p i| ≤ Real.pi) : ‖p‖ ≤ 4 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
    (by simpa using (hp i).trans Real.pi_lt_four.le)

variable {A : ℕ → ℝ} {F : FormClass} {g : StepGrid} {κ : Lattice → ℝ} {D : Finset Lattice}

private theorem principal_amplitude_near_one (hg : g.IsRegular A) (x : Fin 2 → ℝ) :
    ‖amplitudeProduct g (Bg.aliasMomentum g.mat (realMomentum x) 0) - 1‖ ≤ 64 * ‖x‖ ^ 2 := by
  let k i := (Bg.aliasMomentum g.mat (realMomentum x) 0 i).re
  let P := amplitude g (realMomentum k)
  have hk : ‖k‖ ≤ 2 * ‖x‖ / (g.side : ℝ) := by
    rw [← norm_realMomentum_eq k, alias_real_im_zero hg.lawful, ← norm_realMomentum_eq x]
    exact principal_norm g hg.lawful _
  rw [← alias_real_im_zero hg.lawful, amplitudeProduct_real]
  change ‖((‖P‖ ^ 2 : ℝ) : ℂ) - 1‖ ≤ _
  have hP : ‖P‖ ≤ 1 := by
    unfold P amplitude Bg.blockAmplitude
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg hg _), wave_real_norm, mul_one]
    rw [Finset.sum_coe_sort g.block (fun y => g.weight y), weight_sum hg]
  have hphase (y : g.block) : |∑ i, k i * (y.val i : ℝ)| ≤ 8 * ‖x‖ := by
    have hy (i : Fin 2) : |(y.val i : ℝ)| ≤ 2 * (g.side : ℝ) := by
      exact_mod_cast ObsGrid.site_coord_abs_le hg.lawful y.property i
    have hki (i : Fin 2) : |k i| ≤ 2 * ‖x‖ / (g.side : ℝ) :=
      (by simpa using (norm_le_pi_norm k i).trans hk)
    have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
    simp only [Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have hb (i : Fin 2) := mul_le_mul (hki i) (hy i) (abs_nonneg _)
      (show 0 ≤ 2 * ‖x‖ / (g.side : ℝ) by positivity)
    have he : 2 * ‖x‖ / (g.side : ℝ) * (2 * (g.side : ℝ)) = 4 * ‖x‖ := by field_simp; ring
    linarith only [hb 0, hb 1, he]
  have hr : 1 - 32 * ‖x‖ ^ 2 ≤ P.re := by
    unfold P amplitude Bg.blockAmplitude
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, wave_real_re]
    calc
      _ = ∑ y : g.block, g.weight y * (1 - 32 * ‖x‖ ^ 2) := by
        rw [← Finset.sum_mul, Finset.sum_coe_sort g.block (fun y => g.weight y), weight_sum hg,
          one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg hg y)
        have h := pow_le_pow_left₀ (abs_nonneg _) (hphase y) 2
        rw [sq_abs] at h
        linarith only [h, Real.one_sub_sq_div_two_le_cos (x := ∑ i, k i * (y.val i : ℝ))]
  have he : ‖P‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg P) hP 2
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
  have h := mul_le_mul_of_nonneg_right hP (sub_nonneg.mpr hP)
  linarith only [Complex.re_le_norm P, hr, h]

/-- Upper coefficient chosen for the real inequalities, before the choice of input form class. -/
@[expose] noncomputable def realBound (A : ℕ → ℝ) : ℝ :=
  96 * Real.pi ^ 2 / 4 + 32 * (129 + 6 * restBound A) + (4 * Real.exp 1 + 2)

theorem quotient_real_bounds (hg : g.IsRegular A) (hκ : IsForm F κ)
    (hD : Bg.IsDigitSet g.matᵀ D)
    (hL : ∀ a ∈ D, a ≠ 0 → ∀ p ∈ momentumBox 4 (1 / 16),
      1 / 8 ≤ ‖denominator g κ a p‖)
    (hH : ∀ p ∈ momentumBox 4 (1 / 16), ‖cleared g κ D p‖ ≤ clearedBound A)
    (hQ : ∀ p ∈ momentumBox (7 / 2) (coarseRate A), 1 / 32 ≤ ‖cleared g κ D p‖)
    (hP : ∀ p, ‖p‖ ≤ 5 → ‖denominator g κ 0 p - momentumSquare p‖ ≤ ‖p‖ ^ 4 / 625)
    (x : Fin 2 → ℝ) (hx : ∀ i, |x i| ≤ Real.pi) :
    ∃ u : ℝ, quotientSymbol g κ D (realMomentum x) = (u : ℂ) ∧
      (1 / (2 * clearedBound A)) * latticeSymbol x ≤ u ∧ u ≤ realBound A * latticeSymbol x ∧
      |u - latticeSymbol x| ≤ realBound A * (∑ i, x i ^ 2) ^ 2 := by
  let p := realMomentum x
  let s := ∑ i, x i ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hx4 := norm_cube hx
  have hp4 : p ∈ momentumBox 4 (1 / 16) := by
    refine ⟨fun i => ?_, fun i => by norm_num [p, realMomentum]⟩
    simpa [p, realMomentum] using (hx i).trans_lt Real.pi_lt_four
  have hp7 : p ∈ momentumBox (7 / 2) (coarseRate A) := by
    refine ⟨fun i => ?_, fun i => by simpa [p, realMomentum] using coarseRate_pos A⟩
    simpa [p, realMomentum] using (hx i).trans_lt (by linarith [Real.pi_lt_d2])
  obtain ⟨d, hd, hde⟩ := denominator_real hg.lawful hκ x 0
  obtain ⟨H, hH0, hHe⟩ := cleared_real (D := D) hg hκ x
    (fun i => (hx i).trans Real.pi_lt_four.le)
  have hHs := hH p hp4
  rw [hHe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hH0])] at hHs
  have hHl := hQ p hp7
  rw [hHe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hH0])] at hHl
  have hHp : 0 < H := by linarith only [hHl]
  have hS : momentumSquare p = (s : ℂ) := by simp [momentumSquare, p, s, realMomentum]
  have hErr := hP p (by rw [norm_realMomentum_eq]; linarith only [hx4])
  rw [hde, hS, norm_realMomentum_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    at hErr
  have hs2 : ‖x‖ ^ 2 ≤ s := norm_sq_le_sum_sq x
  have h4 : ‖x‖ ^ 4 ≤ 16 * ‖x‖ ^ 2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg x) hx4 2
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖x‖)]
  have hdl : s / 2 ≤ d := by linarith only [(abs_le.mp hErr).1, h4, hs2, hs]
  have hdu : d ≤ 3 * s := by linarith only [(abs_le.mp hErr).2, h4, hs2, hs]
  have hbound : 0 < clearedBound A := clearedBound_pos A
  have hr := restBound_pos A
  have hLo : 0 ≤ latticeSymbol x :=
    Finset.sum_nonneg fun i _ => by linarith only [Real.cos_le_one (x i)]
  refine ⟨d / H, ?_, ?_, ?_, ?_⟩
  · rw [quotientSymbol, hde, hHe, Complex.ofReal_div]
  · rw [le_div_iff₀ hHp]
    calc
      _ ≤ (1 / (2 * clearedBound A)) * latticeSymbol x * clearedBound A :=
        mul_le_mul_of_nonneg_left hHs (by positivity)
      _ = latticeSymbol x / 2 := by field_simp
      _ ≤ _ := by linarith only [latticeSymbol_le_square x, hdl]
  · have h1 : d / H ≤ (96 * Real.pi ^ 2 / 4) * latticeSymbol x := by
      rw [div_le_iff₀ hHp]
      have h2 := latticeSymbol_ge_square x hx
      have he : (96 * Real.pi ^ 2 / 4) * ((4 / Real.pi ^ 2) * s) = 96 * s := by
        field_simp
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 96 * Real.pi ^ 2 / 4 by positivity)
      rw [he] at h3
      have h4' := mul_le_mul_of_nonneg_left hHl
        (show 0 ≤ 96 * Real.pi ^ 2 / 4 * latticeSymbol x by positivity)
      linarith only [hdu, h3, h4']
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hLo)
    have hn : 0 ≤ 32 * (129 + 6 * restBound A) + (4 * Real.exp 1 + 2) := by positivity
    unfold realBound
    linarith only [hn]
  · have hH1 : |H - 1| ≤ (64 + 3 * restBound A) * s := by
      have hA : ‖amplitudeProduct g (Bg.aliasMomentum g.mat p 0) - 1‖ ≤ 64 * ‖x‖ ^ 2 :=
        principal_amplitude_near_one hg x
      have hR := remainder_bound hg hD (p := p) hp4
        (fun a ha hne => hL a ha hne p hp4)
      have hEq : ‖(H : ℂ) - 1‖ ≤ ‖amplitudeProduct g (Bg.aliasMomentum g.mat p 0) - 1‖ +
          ‖denominator g κ 0 p‖ * ‖remainder g κ D p‖ := by
        rw [← hHe, cleared]
        have he (a b : ℂ) : a + b - 1 = (a - 1) + b := by ring
        rw [he, ← norm_mul]
        exact norm_add_le _ _
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        hde, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd] at hEq
      have hR' : ‖remainder g κ D p‖ ≤ restBound A := hR
      have hDR := mul_le_mul hdu hR' (norm_nonneg _) (by positivity : 0 ≤ 3 * s)
      simp only [Complex.ofReal_one] at hEq
      nlinarith only [hEq, hA, hDR, hs2]
    have hdS : |d - s| ≤ s ^ 2 := by
      have h := pow_le_pow_left₀ (sq_nonneg ‖x‖) hs2 2
      nlinarith only [hErr, h, pow_nonneg (norm_nonneg x) 4]
    have hsq : |d / H - s| ≤ 32 * (129 + 6 * restBound A) * s ^ 2 := by
      rw [div_sub' hHp.ne', abs_div, abs_of_pos hHp, div_le_iff₀ hHp]
      have he : d - H * s = (d - s) - s * (H - 1) := by ring
      rw [he]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hs]
      have h := mul_le_mul_of_nonneg_left hH1 hs
      have h' := mul_le_mul_of_nonneg_left hHl
        (show 0 ≤ 32 * (129 + 6 * restBound A) * s ^ 2 by positivity)
      nlinarith only [hdS, h, h', sq_nonneg s, mul_nonneg hr.le (sq_nonneg s)]
    have hΔ : |s - latticeSymbol x| ≤ (4 * Real.exp 1 + 2) * s ^ 2 := by
      by_cases hx1 : ‖x‖ ≤ 1
      · have h := latticeSymbol_quartic hx1
        rw [hS, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h
        have hh := pow_le_pow_left₀ (sq_nonneg ‖x‖) hs2 2
        have h' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * Real.exp 1 by positivity)
        nlinarith only [h, h', sq_nonneg s]
      · have hh : 1 ≤ s := (by
          simpa using pow_le_pow_left₀ zero_le_one (le_of_not_ge hx1) 2 : 1 ≤ ‖x‖ ^ 2).trans hs2
        rw [abs_of_nonneg (sub_nonneg.mpr (latticeSymbol_le_square x))]
        have h' := mul_le_mul_of_nonneg_right hh hs
        have h'' := mul_nonneg (Real.exp_pos 1).le (sq_nonneg s)
        nlinarith only [hLo, h', h'', sq_nonneg s]
    have he : d / H - latticeSymbol x = (d / H - s) + (s - latticeSymbol x) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add hsq hΔ).trans ?_)
    have h := mul_nonneg (show 0 ≤ 96 * Real.pi ^ 2 / 4 by positivity) (sq_nonneg s)
    unfold realBound
    nlinarith only [h]

end SigmaModel.FreeStep
