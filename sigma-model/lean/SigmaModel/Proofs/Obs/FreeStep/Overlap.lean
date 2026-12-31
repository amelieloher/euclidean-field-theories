module

public import SigmaModel.Proofs.Obs.FreeStep.CoarseBounds

/-! Period matching of the cleared quotient in `FreeStep` (L847, L6697). -/

public section

open scoped Matrix

namespace SigmaModel.FreeStep

private theorem update_eq_periodShift (p : Fin 2 → ℂ) (i : Fin 2) :
    Function.update p i (p i + (2 * Real.pi : ℝ)) = p + periodShift (Pi.single i 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [periodShift]
  · simp [Function.update_of_ne h, periodShift, Pi.single_eq_of_ne h]

private theorem amplitudeProduct_shift (g : StepGrid) (p : Fin 2 → ℂ) (n : Lattice) :
    amplitudeProduct g (p + periodShift n) = amplitudeProduct g p := by
  have h : -(p + periodShift n) = -p + periodShift (-n) := by
    rw [periodShift_neg]
    abel
  simp only [amplitudeProduct, amplitude, Bg.blockAmplitude, h, wave_shift]

private theorem nonzero_principal_of_overlap {A : ℕ → ℝ} {g : StepGrid}
    {κ : Lattice → ℝ} {p : Fin 2 → ℂ}
    (hp : p ∈ momentumBox (7 / 2) (coarseRate A))
    (hP : ‖denominator g κ 0 p - momentumSquare p‖ ≤ ‖p‖ ^ 4 / 625)
    (hN : ‖p‖ ≤ 5) (hi : ∃ i, 2 ≤ |(p i).re|) :
    denominator g κ 0 p ≠ 0 := by
  have hI (i : Fin 2) : |(p i).im| ≤ 1 / 16 :=
    (hp.2 i).le.trans ((min_le_left _ _).trans (by norm_num))
  have he : (momentumSquare p).re = (∑ i, (p i).re ^ 2) - ∑ i, (p i).im ^ 2 := by
    simp [momentumSquare, pow_two, Complex.mul_re]
    ring
  obtain ⟨i, hi⟩ := hi
  have hR : 4 ≤ ∑ j, (p j).re ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hi 2
    rw [sq_abs] at h
    norm_num at h
    exact h.trans (Finset.single_le_sum (fun j _ => sq_nonneg (p j).re) (Finset.mem_univ i))
  have hM (i : Fin 2) : (p i).im ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hI i) 2
  have h1 : ‖denominator g κ 0 p - momentumSquare p‖ ≤ 1 :=
    hP.trans ((div_le_iff₀ (by norm_num : 0 < (625 : ℝ))).mpr
      (by norm_num at *; nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hN 4]))
  have h2 := (Complex.abs_re_le_norm _).trans h1
  simp only [Complex.sub_re, he, Fin.sum_univ_two] at h2 hR
  intro h
  rw [h, Complex.zero_re] at h2
  linarith only [(abs_le.mp h2).1, hR, hM 0, hM 1]

theorem quotient_periodic_overlap {A : ℕ → ℝ} {g : StepGrid} {κ : Lattice → ℝ}
    {D : Finset Lattice} (hg : g.IsLawful) (hD : Bg.IsDigitSet g.matᵀ D)
    (h0 : (0 : Lattice) ∈ D)
    (hP : ∀ p, ‖p‖ ≤ 5 → ‖denominator g κ 0 p - momentumSquare p‖ ≤ ‖p‖ ^ 4 / 625) :
    ∀ p n, p ∈ momentumBox (7 / 2) (coarseRate A) →
      p + periodShift n ∈ momentumBox (7 / 2) (coarseRate A) →
      quotientSymbol g κ D (p + periodShift n) = quotientSymbol g κ D p := by
  intro p n hp hpn
  by_cases hn : n = 0
  · subst n
    have he : periodShift (0 : Lattice) = 0 := by funext i; simp [periodShift]
    rw [he, add_zero]
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hshift : 6 < |(periodShift n i).re| := by
    have hni : (1 : ℤ) ≤ |n i| := by have := abs_pos.mpr hi; omega
    have hni' : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast hni
    simp only [periodShift, Complex.mul_re, Complex.ofReal_re, Complex.intCast_re,
      Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero, abs_mul,
      abs_of_pos Real.two_pi_pos]
    linarith only [Real.pi_gt_three, mul_le_mul_of_nonneg_left hni' Real.two_pi_pos.le]
  have he : (periodShift n i).re = ((p + periodShift n) i).re - (p i).re := by simp
  have ht := abs_sub ((p + periodShift n) i).re (p i).re
  rw [← he] at ht
  have hpr (i : Fin 2) : |(p i).re| < 4 := (hp.1 i).trans (by norm_num)
  have hpnr (i : Fin 2) : |((p + periodShift n) i).re| < 4 := (hpn.1 i).trans (by norm_num)
  have hs := coarseRate_pos A
  have hsmall : coarseRate A ≤ 1 / 16 := (min_le_left _ _).trans (by norm_num)
  have hN := norm_le_five (show p ∈ momentumBox 4 (1 / 16) from
    ⟨hpr, fun i => (hp.2 i).trans_le hsmall⟩)
  have hN' := norm_le_five (show p + periodShift n ∈ momentumBox 4 (1 / 16) from
    ⟨hpnr, fun i => (hpn.2 i).trans_le hsmall⟩)
  have hd := nonzero_principal_of_overlap hp (hP p hN) hN
    ⟨i, by linarith only [hshift, ht, hpnr i]⟩
  have hd' := nonzero_principal_of_overlap hpn (hP _ hN') hN'
    ⟨i, by linarith only [hshift, ht, hpr i]⟩
  let f k := amplitudeProduct g k / ((g.side : ℂ) ^ 2 * waveSymbol κ k)
  have hF : Bg.MomentumPeriodic f := by
    intro j k
    rw [update_eq_periodShift]
    simp only [f, amplitudeProduct_shift, waveSymbol_shift]
  rw [quotient_eq_inverse h0 hd', quotient_eq_inverse h0 hd]
  have h := Bg.AliasReindex.proof g.mat D D (grid_det_ne hg) hD hD f hF p n
  change (∑ a : D, f (Bg.aliasMomentum g.mat (p + periodShift n) a)) =
    ∑ a : D, f (Bg.aliasMomentum g.mat p a) at h
  change (1 + ∑ a : D, f (Bg.aliasMomentum g.mat (p + periodShift n) a))⁻¹ =
    (1 + ∑ a : D, f (Bg.aliasMomentum g.mat p a))⁻¹
  rw [h]

end SigmaModel.FreeStep
