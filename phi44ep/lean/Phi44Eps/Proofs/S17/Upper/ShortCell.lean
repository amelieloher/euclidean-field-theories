module

public import Phi44Eps.Proofs.S17.Upper.Inputs
import Phi44Eps.Proofs.S17.Upper.CovarianceTerm
import Phi44Eps.Proofs.S17.Upper.Numbers
import Phi44Eps.Proofs.S17.Upper.Scales
import Phi44Eps.Proofs.S17.Upper.ShortAssembly
import Phi44Eps.Proofs.S17.Upper.Static

/-!
# The remainder in one cell at short lengths

Step 3 of the proof of Proposition 17.8 (paper, lines 7430–7441): e.junc.cell for `4s₀ ≤ s ≤ r_*`. Both terms of e.junc.dF are small. `cell_wave` bounds the vectors `b̂` and `b` of line 7397.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

variable {K : GoodTorusConstants} {c C₁ C₂ E Rmax : ℝ} {J : JunctionConstants} {M : ObsModel}

/-- `b̂ ≥ 0`, `b ≥ 0`, `|b̂|_*² ≤ Λ⁷ R^{2α}|u|²` and `|b|_*² ≤ Λ⁹ R^{2α}|u|²` (line 7397). -/
theorem cell_wave (I : CellInputs K c C₁ C₂ E J M Rmax) {T κ : ℝ} (hT : T ≤ Rmax) (hg : M.IsGoodRate J T (κ / 2)) {u : M.Fld} (hu : 0 ≤ u) {x₀ : TorusSite M.N}
    (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ M.farLength J T κ) :
    let R := M.farLength J T κ
    let b := M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u
    0 ≤ M.cellWave J T κ u ∧ 0 ≤ b ∧ starNormSq (c / 8) R x₀ (M.cellWave J T κ u) ≤ J.Λ ^ 7 * (R ^ (2 * M.α) * sqNorm u) ∧
      starNormSq (c / 8) R x₀ b ≤ J.Λ ^ 9 * (R ^ (2 * M.α) * sqNorm u) := by
  intro R b
  have hs₀ := I.two_le
  have hΛ0 := I.Λ_pos
  have hc := I.c_pos
  have hc' := I.c_le
  obtain ⟨-, -, hℓ4, -, -, hℓr, hrR, hRT, -⟩ := scales I.adm (by linarith only [I.k_large]) I.one_le hg
  have hr2 : 2 ≤ M.midLength J T κ := by linarith only [hs₀, hℓ4, hℓr]
  have hR2 : 2 ≤ R := hr2.trans hrR
  have hR0 : 0 < R := by linarith only [hR2]
  have hRm : R ≤ Rmax := hRT.trans hT
  have hRs : M.s₀ ≤ R := by linarith only [hs₀, hℓ4, hℓr, hrR]
  have hW : 0 ≤ R ^ (2 * M.α) * sqNorm u := mul_nonneg (Real.rpow_nonneg hR0.le _) (sum_nonneg fun x _ => sq_nonneg _)
  obtain ⟨h1, h2⟩ := wave_bound hR2 hr2 hrR hc.le (by linarith only [hc']) hΛ0.le (I.cov_nonneg R hRs hRm) (I.cov_sum R hRs hRm) u hu x₀ hsupp
  have h3 : starNormSq (c / 8) R x₀ (M.cellWave J T κ u) ≤ J.Λ ^ 7 * (R ^ (2 * M.α) * sqNorm u) := by
    refine h2.trans ?_
    calc _ = (momentConst ^ 2 * J.Λ) ^ 2 * Real.exp (c / 4) * (R ^ (2 * M.α) * sqNorm u) := by ring
      _ ≤ (J.Λ ^ 2 * J.Λ) ^ 2 * J.Λ * (R ^ (2 * M.α) * sqNorm u) := by
          have a1 := momentConst_pos.le
          have a2 := I.moment_le
          have a3 := I.exp_le
          gcongr
      _ = _ := by ring
  refine ⟨h1, fun x => sum_nonneg fun y _ => mul_nonneg (smooth_entry_nonneg _ x y) (h1 y), h3, ?_⟩
  have h4 := star_convolution (c := c / 8) (by positivity) hR0 (isConv_smooth (M := M) (M.midLength J T κ)) (smooth_entry_nonneg _) (M.cellWave J T κ u) x₀
  have h5 : mass (c / 8 / R) (M.smooth (M.midLength J T κ)) ≤ J.Λ := by
    refine I.mass_smooth hr2 (by positivity) ?_
    rw [div_mul_eq_mul_div, div_le_one hR0]
    nlinarith only [mul_le_mul_of_nonneg_left hrR hc.le, hc', hR0]
  have h6 : 0 ≤ mass (c / 8 / R) (M.smooth (M.midLength J T κ)) := mass_nonneg _ fun x => smooth_entry_nonneg _ x 0
  have h7 : 0 ≤ starNormSq (c / 8) R x₀ (M.cellWave J T κ u) := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  calc _ ≤ mass (c / 8 / R) (M.smooth (M.midLength J T κ)) ^ 2 * starNormSq (c / 8) R x₀ (M.cellWave J T κ u) := h4
    _ ≤ J.Λ ^ 2 * (J.Λ ^ 7 * (R ^ (2 * M.α) * sqNorm u)) := by gcongr
    _ = _ := by ring

/-- **Step 3**: e.junc.cell for `s ≤ r_*`. `hfast` is Proposition 17.6(iii). -/
theorem short_cell (I : CellInputs K c C₁ C₂ E J M Rmax) {T κ : ℝ} (hT : T ≤ Rmax) (hg : M.IsGoodRate J T (κ / 2)) {h u : M.Fld} {x₀ : TorusSite M.N}
    (hsize : M.size (M.farLength J T κ) x₀ h ≤ J.Λ) (hu : 0 ≤ u) (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ M.farLength J T κ)
    (hfast : ∀ b' : M.Fld, 0 ≤ b' → ∫ η, M.fast (.ofReal (M.farLength J T κ)) h κ (M.smooth (M.midLength J T κ) *ᵥ b') η ^ 2 ∂M.etaLaw (.ofReal (M.farLength J T κ)) h ≤
      J.Λ ^ (E - junctionC₃ * J.k / 2) * M.length (.ofReal T) κ ^ M.α * starNormSq (c / 8) (M.farLength J T κ) x₀ b')
    {s : ℝ} (hs : 4 * M.s₀ ≤ s) (hst : s ≤ M.slowLength J T κ) :
    M.weightedSq (M.farLength J T κ) h x₀ s (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q) ≤
      .ofReal (J.Λ ^ (-5 : ℝ) * (s / M.slowLength J T κ) ^ (1 / 2 : ℝ) * (M.farLength J T κ ^ (2 * M.α) * sqNorm u)) := by
  have hs₀ := I.two_le
  have hΛ0 := I.Λ_pos
  have hc := I.c_pos
  have hc' := I.c_le
  obtain ⟨hκ, -, hℓ4, -, htR, -, -, hRT, hκθ⟩ := scales I.adm (by linarith only [I.k_large]) I.one_le hg
  obtain ⟨w1, w2, w3, w4⟩ := cell_wave I hT hg hu hsupp
  set R := M.farLength J T κ with hR
  set ℓ := M.length (.ofReal T) κ with hℓ
  set bh := M.cellWave J T κ u with hbh
  set b := M.smooth (M.midLength J T κ) *ᵥ bh with hb
  have hs2 : 2 ≤ s := by linarith only [hs₀, hs]
  have hs0 : 0 < s := by linarith only [hs2]
  have hs1 : M.s₀ < s := by linarith only [hs₀, hs]
  have hsR : s ≤ R := hst.trans htR
  have hR0 : 0 < R := hs0.trans_le hsR
  have hℓ0 : 0 < ℓ := by linarith only [hs₀, hℓ4]
  have hRm : R ≤ Rmax := hRT.trans hT
  have hu0 : 0 ≤ sqNorm u := sum_nonneg fun x _ => sq_nonneg _
  set W := R ^ (2 * M.α) * sqNorm u with hW
  have hW0 : 0 ≤ W := mul_nonneg (Real.rpow_nonneg hR0.le _) hu0
  have hstar : sqNorm b ≤ J.Λ ^ 9 * W := by
    refine le_trans (sum_le_sum fun x _ => le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)) w4
    have h1 : 0 ≤ torusNorm (x - x₀) := norm_nonneg _
    positivity
  have hsb : 0 ≤ sqNorm b := sum_nonneg fun x _ => sq_nonneg _
  have hRα := Real.rpow_nonneg hR0.le M.α
  -- the first term
  have hA := short_static I.adm (hs2.trans hsR) hs2 hsR hc.le (by linarith only [hc']) hΛ0.le hΛ0.le hΛ0.le hs1 (I.cov_nonneg s hs1.le (hsR.trans hRm)) (I.cov_sum s hs1.le (hsR.trans hRm))
    h u hu x₀ hsupp (fun ker hk v => I.conv_const R s h x₀ ker hs hsR hRm hsize hk v)
  have hA' : J.Λ * (momentConst ^ 2 * J.Λ) ^ 2 * Real.exp (c / 4) * J.Λ * s ^ (2 * M.α) * sqNorm u ≤ J.Λ ^ 9 * (s / R) ^ (2 * M.α) * W := by
    have a1 := momentConst_pos.le
    have a2 := I.moment_le
    have a3 := I.exp_le
    have a4 : (s / R) ^ (2 * M.α) * R ^ (2 * M.α) = s ^ (2 * M.α) := by rw [← Real.mul_rpow (by positivity) hR0.le, div_mul_cancel₀ _ hR0.ne']
    have a5 := Real.rpow_nonneg hs0.le (2 * M.α)
    calc _ ≤ J.Λ * (J.Λ ^ 2 * J.Λ) ^ 2 * J.Λ * J.Λ * s ^ (2 * M.α) * sqNorm u := by gcongr
      _ = J.Λ ^ 9 * ((s / R) ^ (2 * M.α) * R ^ (2 * M.α)) * sqNorm u := by rw [a4]; ring
      _ = _ := by rw [hW]; ring
  -- the second term
  have hB₄ : 0 ≤ J.Λ * R ^ (M.α / 2) * √(sqNorm b) := mul_nonneg (mul_nonneg hΛ0.le (Real.rpow_nonneg hR0.le _)) (Real.sqrt_nonneg _)
  have hB := fast_sites_bound I.adm hs1 hsR h b hκ x₀ (D := J.Λ) (Λ := J.Λ) (l := cutRadius C₁ J.Λ R s) I.C₂_nonneg hB₄
    (fun q F hF => I.grad s q (by linarith only [hs₀, hs]) (hsR.trans hRm) F hF)
    (fun F f hF hf hh => I.near R s M.s₀ h x₀ hs hsR hRm le_rfl hs1.le hsize F f hF hf hh)
    (I.far R s κ h b x₀ hs hsR hRm hsize hκ hκθ w2)
    (hfast bh w1) (I.centred R h b (hs.trans hsR) hRm)
  have hl0 : 0 ≤ cutRadius C₁ J.Λ R s := mul_nonneg I.C₁_pos.le (add_nonneg hΛ0.le (Real.log_nonneg ((one_le_div hs0).2 hsR)))
  have hsα := Real.rpow_nonneg hs0.le M.α
  have hℓα := Real.rpow_nonneg hℓ0.le M.α
  have hE0 := Real.rpow_nonneg hΛ0.le (E - junctionC₃ * J.k / 2)
  have hexp := (Real.exp_pos (-J.Λ)).le
  have hexp2 := (Real.exp_pos (-2 * J.Λ)).le
  have hsRq : 0 ≤ s / R := by positivity
  have hR2α := Real.rpow_nonneg hR0.le (2 * M.α)
  have hst0 : 0 ≤ starNormSq (c / 8) R x₀ bh := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hst0' : 0 ≤ starNormSq (c / 8) R x₀ b := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hB' : J.Λ * cutRadius C₁ J.Λ R s ^ 9 * s ^ M.α * (J.Λ ^ 2 * (J.Λ ^ (E - junctionC₃ * J.k / 2) * ℓ ^ M.α * starNormSq (c / 8) R x₀ bh) +
        Real.exp (-J.Λ) * (4 * (J.Λ * R ^ (M.α / 2) * √(sqNorm b)) ^ 2)) + Real.exp (-2 * J.Λ) * (s / R) * R ^ (2 * M.α) * starNormSq (c / 8) R x₀ b ≤
      J.Λ * cutRadius C₁ J.Λ R s ^ 9 * s ^ M.α * (J.Λ ^ 2 * (J.Λ ^ (E - junctionC₃ * J.k / 2) * ℓ ^ M.α * (J.Λ ^ 7 * W)) + Real.exp (-J.Λ) * (J.Λ ^ 12 * R ^ M.α * W)) +
        Real.exp (-2 * J.Λ) * (s / R) * R ^ (2 * M.α) * (J.Λ ^ 9 * W) := by
    have a1 : 4 * (J.Λ * R ^ (M.α / 2) * √(sqNorm b)) ^ 2 ≤ J.Λ ^ 12 * R ^ M.α * W := by
      have b1 : (R ^ (M.α / 2)) ^ 2 = R ^ M.α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        congr 1
        push_cast
        ring
      have b2 : 4 ≤ J.Λ := le_trans (by norm_num) I.Λ_ge
      calc _ = 4 * (J.Λ ^ 2 * R ^ M.α * sqNorm b) := by rw [mul_pow, mul_pow, b1, Real.sq_sqrt hsb]
        _ ≤ J.Λ * (J.Λ ^ 2 * R ^ M.α * (J.Λ ^ 9 * W)) := by gcongr
        _ = _ := by ring
    gcongr
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hst0')] at hB
  have hlast := short_cell_bound I.adm J T hκ hs1 hsR h u x₀ (hA.trans (ENNReal.ofReal_le_ofReal hA')) (hB.trans (ENNReal.ofReal_le_ofReal hB'))
  refine hlast.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = .ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (short_numbers I.Λ_ge I.k_ge I.pow_le I.alpha_bounds hℓ0 rfl rfl hs0 hst I.C₁_pos I.C₁_le hW0)

end Phi44Eps.Proofs.Upper
