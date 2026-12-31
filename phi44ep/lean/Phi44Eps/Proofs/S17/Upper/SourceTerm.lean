module

public import Phi44Eps.Proofs.S17.Upper.Masses
import Phi44Eps.Proofs.S17.Upper.SourceVariation
import Phi44Eps.Proofs.S17.Upper.StaticVector

/-!
# The first static term at long lengths

The first term of e.junc.static3 (paper, lines 7452–7457): the variation of the covariance with the source contributes at most `Λ^C ḡ² R^{2α} |u|²`. The smoothing kernel `K_s^{1/2}` in front is
removed by e.junc.conv for functions of `h_s`, which needs `log(R/s) ≤ Λ`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

variable {K : GoodTorusConstants} {c C₁ C₂ E Rmax : ℝ} {J : JunctionConstants} {M : ObsModel}

private theorem numbers {Λ A B w g S V : ℝ} (hΛ : 1 ≤ Λ) (_hA0 : 0 ≤ A) (hA : A ≤ Λ) (hB0 : 0 ≤ B) (hB : B ≤ Λ) (hw0 : 0 ≤ w) (hw : w ≤ Λ) (hS : 0 ≤ S) (hV : 0 ≤ V) :
    Λ * Λ * Λ ^ 2 * (A * B * g ^ 2 * S * (Λ ^ 35) * w * V) ≤ Λ ^ 42 * g ^ 2 * S * V := by
  have h0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have h1 : A * B * w ≤ Λ * Λ * Λ := mul_le_mul (mul_le_mul hA hB hB0 h0) hw hw0 (by positivity)
  calc _ = (Λ ^ 39 * g ^ 2 * S * V) * (A * B * w) := by ring
    _ ≤ (Λ ^ 39 * g ^ 2 * S * V) * (Λ * Λ * Λ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- The first term for a general test vector `v`. -/
theorem source_term (I : CellInputs K c C₁ C₂ E J M Rmax) {R s : ℝ} (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hR : R ≤ Rmax) (hlog : Real.log (R / s) ≤ J.Λ)
    (h v : M.Fld) (x₀ : TorusSite M.N) (hsize : M.size R x₀ h ≤ J.Λ) :
    M.weightedSq R h x₀ s (fun q => M.smooth s *ᵥ ((M.cov (.ofReal s) - M.covAt (.ofReal s) q) *ᵥ v)) ≤
      .ofReal (J.Λ ^ 42 * J.gbar ^ 2 * s ^ (2 * M.α) * starNormSq (c / 8) R x₀ v) := by
  obtain ⟨Rs, εs, hset⟩ := I.setting
  have hs₀ := I.two_le
  have hΛ := I.one_le
  have hΛ0 := I.Λ_pos
  have hs0 : 0 < s := by linarith only [hs₀, hs]
  have hR0 := hs0.trans_le hsR
  have hc := I.c_pos
  have hc' := I.c_le
  have hstar : 0 ≤ starNormSq (c / 8) R x₀ v := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have h1 := I.conv R s h x₀ (halfSmoothKernel M.N s) hs hsR hR hsize
    (fun x => by have := smooth_entry_nonneg (M := M) s x 0; rwa [ObsModel.smooth, halfSmoothMatrix, Matrix.circulant_apply, sub_zero] at this)
    hlog (fun q => (M.cov (.ofReal s) - M.covAt (.ofReal s) q) *ᵥ v)
  have h2 : kernelNorm c R (halfSmoothKernel M.N s) ≤ J.Λ := by
    have e : halfSmoothKernel M.N s = fun x => M.smooth s x 0 := by
      funext x
      rw [ObsModel.smooth, halfSmoothMatrix, Matrix.circulant_apply, sub_zero]
    rw [e, kernelNorm_eq_mass]
    refine I.mass_smooth (by linarith only [hs₀, hs]) (by positivity) ?_
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith only [hc', hsR, hs0]
  have h2' : 0 ≤ kernelNorm c R (halfSmoothKernel M.N s) := by
    refine sum_nonneg fun x _ => mul_nonneg ?_ (Real.exp_pos _).le
    have := smooth_entry_nonneg (M := M) s x 0
    rwa [ObsModel.smooth, halfSmoothMatrix, Matrix.circulant_apply, sub_zero] at this
  have h3 := source_variation_weighted hset I.adm (c := c) (D := J.Λ ^ 35) (show M.s₀ < s by linarith only [hs₀, hs]) hsR hR hc (by positivity) h v x₀ fun y => by
    obtain ⟨a1, a2⟩ := I.size 17 (by simp) R s h y hs hsR hR
    refine ⟨a1, a2.trans ?_⟩
    have hd : 0 ≤ torusNorm (y - x₀) / R := div_nonneg (norm_nonneg _) hR0.le
    have a3 := size_shift_linear hR0 h x₀ y
    have a4 : 0 ≤ M.size R y h := zero_le_one.trans (one_le_obsSize hR0.le y h)
    have a5 : 2 ≤ J.Λ := le_trans (by norm_num) I.Λ_ge
    have a6 : 1 + M.size R y h ≤ J.Λ ^ 2 * (1 + torusNorm (y - x₀) / R) := by
      have b1 := mul_le_mul_of_nonneg_left hsize (add_nonneg zero_le_one hd)
      have b2 : 1 ≤ (1 + torusNorm (y - x₀) / R) * J.Λ := one_le_mul_of_one_le_of_one_le (by linarith only [hd]) hΛ
      have b3 : 0 ≤ (1 + torusNorm (y - x₀) / R) * J.Λ := zero_le_one.trans b2
      nlinarith only [a3, b1, b2, mul_nonneg b3 (sub_nonneg.2 a5)]
    calc J.Λ * (1 + M.size R y h) ^ 17 ≤ J.Λ * (J.Λ ^ 2 * (1 + torusNorm (y - x₀) / R)) ^ 17 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [a4]) a6 17) hΛ0.le
      _ = _ := by ring
  refine h1.trans ((mul_le_mul' le_rfl h3).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2' h2 2) (by positivity)) ?_)
    (numbers hΛ (K.Ck_pos 0).le (I.Ck_le 0 (by simp)) (K.Ck_pos 17).le (I.Ck_le 17 (by simp)) (by positivity) I.weight_le (Real.rpow_nonneg hs0.le _) hstar))
  have := K.Ck_pos 0
  have := K.Ck_pos 17
  positivity

/-- **The first term of e.junc.static3** (line 7454), for the vector `v = K_R^{1/2}u + D_{s,R}b`. -/
theorem source_term_cell (I : CellInputs K c C₁ C₂ E J M Rmax) {R s r : ℝ} (hs : 4 * M.s₀ ≤ s) (hsR : s ≤ R) (hR : R ≤ Rmax) (hr : 2 ≤ r) (hrR : r ≤ R)
    (hlog : Real.log (R / s) ≤ J.Λ) (h u : M.Fld) (x₀ : TorusSite M.N) (hsize : M.size R x₀ h ≤ J.Λ) (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ R) :
    let b := M.smooth r *ᵥ (M.smooth r *ᵥ (M.cov (.ofReal R) *ᵥ (M.smooth R *ᵥ u)))
    let v := M.smooth R *ᵥ u + M.window s (.ofReal R) *ᵥ b
    M.weightedSq R h x₀ s (fun q => M.smooth s *ᵥ ((M.cov (.ofReal s) - M.covAt (.ofReal s) q) *ᵥ v)) ≤
      .ofReal (J.Λ ^ 54 * J.gbar ^ 2 * (R ^ (2 * M.α) * sqNorm u)) := by
  intro b v
  have hs₀ := I.two_le
  have hΛ := I.one_le
  have hΛ0 := I.Λ_pos
  have hs0 : 0 < s := by linarith only [hs₀, hs]
  have hR0 := hs0.trans_le hsR
  have hc := I.c_pos
  have hc' := I.c_le
  have hu : 0 ≤ sqNorm u := sum_nonneg fun x _ => sq_nonneg _
  have ha : 0 ≤ c / 8 / R := by positivity
  have har : ∀ t ≤ R, c / 8 / R * t ≤ 1 := fun t ht => by
    rw [div_mul_eq_mul_div, div_le_one hR0]
    nlinarith only [mul_le_mul_of_nonneg_left ht hc.le, hc', hR0]
  have h1 := static_vector_bound I.adm hs0 hsR hc.le hΛ (I.cov_entry_nonneg (by linarith only [hs₀, hs, hsR]) hR)
    (fun x y => window_entry_nonneg I.adm hs0 hsR x y) (I.mass_smooth (by linarith only [hs₀, hs, hsR]) ha (har R le_rfl)) (I.mass_smooth hr ha (har r hrR))
    (I.mass_cov (by linarith only [hs₀, hs, hsR]) hR ((div_le_div_iff_of_pos_right hR0).2 (by linarith only [hc])))
    (I.window s R _ (by linarith only [hs₀, hs]) hsR ha (har R le_rfl)) u x₀ hsupp
  refine (source_term I hs hsR hR hlog h v x₀ hsize).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : s ^ (2 * M.α) * (R / s) ^ (2 * M.α) = R ^ (2 * M.α) := by
    rw [← Real.mul_rpow hs0.le (by positivity), mul_div_cancel₀ _ hs0.ne']
  have h3 : 2 * (J.Λ ^ 2 + J.Λ ^ 10) * Real.exp (c / 4) ≤ J.Λ ^ 12 := by
    have a1 : J.Λ ^ 2 ≤ J.Λ ^ 10 := pow_le_pow_right₀ hΛ (by norm_num)
    have a2 : 4 ≤ J.Λ := le_trans (by norm_num) I.Λ_ge
    calc _ ≤ 4 * J.Λ ^ 10 * J.Λ := mul_le_mul (by linarith only [a1]) I.exp_le (Real.exp_pos _).le (by positivity)
      _ ≤ J.Λ * J.Λ ^ 10 * J.Λ := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ (R / s) ^ (2 * M.α) := by positivity
  calc _ ≤ J.Λ ^ 42 * J.gbar ^ 2 * s ^ (2 * M.α) * (J.Λ ^ 12 * (R / s) ^ (2 * M.α) * sqNorm u) :=
        mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by positivity)
    _ = J.Λ ^ 54 * J.gbar ^ 2 * ((s ^ (2 * M.α) * (R / s) ^ (2 * M.α)) * sqNorm u) := by ring
    _ = _ := by rw [h2]

end Phi44Eps.Proofs.Upper
