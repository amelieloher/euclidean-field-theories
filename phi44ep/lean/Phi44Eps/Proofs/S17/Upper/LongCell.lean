module

public import Phi44Eps.Proofs.S17.Upper.Inputs
import Phi44Eps.Proofs.S17.Upper.CovarianceTerm
import Phi44Eps.Proofs.S17.Upper.LongAssembly
import Phi44Eps.Proofs.S17.Upper.Numbers
import Phi44Eps.Proofs.S17.Upper.Scales
import Phi44Eps.Proofs.S17.Upper.ShortCell
import Phi44Eps.Proofs.S17.Upper.SourceTerm

/-!
# The remainder in one cell at long lengths

Step 4 of the proof of Proposition 17.8 (paper, lines 7443–7476): e.junc.cell for `r_* ≤ s ≤ R`. The two terms of e.junc.dF cancel up to the three static terms and `ℓ^{-α} ∂f_s`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {K : GoodTorusConstants} {c C₁ C₂ E Rmax : ℝ} {J : JunctionConstants} {M : ObsModel}

/-- **Step 4**: e.junc.cell for `s ≥ r_*`. `hdiff` and `hslow` are Lemma 17.7. -/
theorem long_cell (I : CellInputs K c C₁ C₂ E J M Rmax) {T κ : ℝ} (hT : T ≤ Rmax) (hg : M.IsGoodRate J T (κ / 2)) {h u : M.Fld} {x₀ : TorusSite M.N}
    (hsize : M.size (M.farLength J T κ) x₀ h ≤ J.Λ) (hu : 0 ≤ u) (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ M.farLength J T κ)
    {s : ℝ} (hst : M.slowLength J T κ ≤ s) (hsR : s ≤ M.farLength J T κ)
    (hdiff : Differentiable ℝ (M.fastMinusNoise T (M.farLength J T κ) h κ s (M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u)))
    (hslow : M.weightedSq (M.farLength J T κ) h x₀ s
        (fun k => M.smooth s *ᵥ spinGradient (M.fastMinusNoise T (M.farLength J T κ) h κ s (M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u)) k) ≤
      .ofReal (J.Λ ^ (E - junctionC₄ * J.k) * M.length (.ofReal T) κ ^ (2 * M.α) * starNormSq (c / 8) (M.farLength J T κ) x₀ (M.cellWave J T κ u))) :
    M.weightedSq (M.farLength J T κ) h x₀ s (fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q) ≤
      .ofReal (J.Λ ^ (-5 : ℝ) * (M.farLength J T κ ^ (2 * M.α) * sqNorm u)) := by
  have hs₀ := I.two_le
  have hΛ0 := I.Λ_pos
  have hΛ1 := I.one_le
  have hk := I.k_large
  obtain ⟨hκ, -, hℓ4, hℓt, -, hℓr, hrR, hRT, -⟩ := scales I.adm (by linarith only [hk]) hΛ1 hg
  obtain ⟨-, -, w3, -⟩ := cell_wave I hT hg hu hsupp
  obtain ⟨Rs, εs, hset⟩ := I.setting
  have hg0 := hset.gbar_pos
  set R := M.farLength J T κ with hR
  set ℓ := M.length (.ofReal T) κ with hℓ
  set r := M.midLength J T κ with hr
  have hs4 : 4 * M.s₀ ≤ s := hℓ4.trans (hℓt.trans hst)
  have hs0 : 0 < s := by linarith only [hs₀, hs4]
  have hs1 : M.s₀ < s := by linarith only [hs₀, hs4]
  have hR0 : 0 < R := hs0.trans_le hsR
  have hℓ0 : 0 < ℓ := by linarith only [hs₀, hℓ4]
  have hr2 : 2 ≤ r := by linarith only [hs₀, hℓ4, hℓr]
  have hRm : R ≤ Rmax := hRT.trans hT
  have hRe : R = J.Λ ^ J.k * ℓ := rfl
  have hσ := Real.rpow_pos_of_pos hΛ0 J.k
  have hW0 : 0 ≤ R ^ (2 * M.α) * sqNorm u := mul_nonneg (Real.rpow_nonneg hR0.le _) (sum_nonneg fun x _ => sq_nonneg _)
  have hx : R / s ≤ J.Λ ^ J.k := by
    rw [div_le_iff₀ hs0, hRe]
    exact mul_le_mul_of_nonneg_left (hℓt.trans hst) hσ.le
  have hx0 : 0 ≤ R / s := by positivity
  have hlog : Real.log (R / s) ≤ J.Λ := by
    have h1 : R / s ≤ Real.exp J.Λ := hx.trans ((Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith only [hk])).trans (I.pow_le.trans (Real.exp_le_exp.2 (by linarith only [hΛ0]))))
    exact (Real.log_le_log (by positivity) h1).trans_eq (Real.log_exp _)
  have hy : (r / R) ^ 2 = J.Λ ^ (-J.k) := by
    have h1 : r ^ 2 = ℓ * R := Real.sq_sqrt (mul_nonneg hℓ0.le hR0.le)
    rw [div_pow, h1, Real.rpow_neg hΛ0.le, hRe]
    field_simp
  have A₁ := source_term_cell I hs4 hsR hRm hr2 hrR hlog h u x₀ hsize hsupp
  have A₂ := covariance_term I hs4 hsR hRm hr2 hrR h u hu x₀ hsize hsupp
  have A₃ := defect_term I hs4 hsR hRm hr2 hrR h u hu x₀ hsize hsupp
  have H := long_cell_bound I.adm J T hκ hℓ0 hs1 hsR h u x₀ hdiff _ _ _ _ A₁ A₂ A₃ hslow
  refine H.trans ?_
  have hE0 := Real.rpow_nonneg hΛ0.le (E - junctionC₄ * J.k)
  have e1 : (ℓ ^ (-M.α)) ^ 2 * (J.Λ ^ (E - junctionC₄ * J.k) * ℓ ^ (2 * M.α) * starNormSq (c / 8) R x₀ (M.cellWave J T κ u)) ≤
      J.Λ ^ (E - junctionC₄ * J.k) * (J.Λ ^ 7 * (R ^ (2 * M.α) * sqNorm u)) := by
    have h1 : (ℓ ^ (-M.α)) ^ 2 * ℓ ^ (2 * M.α) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le, ← Real.rpow_add hℓ0]
      convert Real.rpow_zero ℓ using 2
      push_cast
      ring
    calc _ = J.Λ ^ (E - junctionC₄ * J.k) * ((ℓ ^ (-M.α)) ^ 2 * ℓ ^ (2 * M.α)) * starNormSq (c / 8) R x₀ (M.cellWave J T κ u) := by ring
      _ ≤ _ := by rw [h1, mul_one]; exact mul_le_mul_of_nonneg_left w3 hE0
  have e2 : 0 ≤ J.Λ ^ (E - junctionC₄ * J.k) * (J.Λ ^ 7 * (R ^ (2 * M.α) * sqNorm u)) := by positivity
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl (add_le_add le_rfl (add_le_add (ENNReal.ofReal_le_ofReal e1) le_rfl))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add e2 (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (4 : ℝ≥0∞) = .ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (long_numbers I.Λ_ge I.k_ge rfl hx hy hW0)

end Phi44Eps.Proofs.Upper
