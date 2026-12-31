module

public import Phi44Eps.Proofs.S17.Sharp.Crude
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sharp.Flux
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S17.Sharp.Visible

/-!
# The visible gradient and the visible flux

Paper `paper/phi44eps.tex`, Proposition 17.6(ii), lines 7204–7209 and 7225–7262, for one rate (`exists_gradient_le`). For `s ≤ Λ³⁰ ℓ` the crude bound is enough. For `s ≥ Λ³⁰ ℓ` the bound of the flux is
`exists_flux_le`, and the gradient differs from the flux by a term with the factor `(s₀/s)^α`. If `𝒲_s[u] = ∞`, then the bound is empty unless `b̂ = 0`, and then the crude bound gives `0`.
-/

public section

open MeasureTheory Real
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

/-- `|∫ f| ≤ ∫⁻ |f|`. -/
private theorem abs_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω → ℝ) : ENNReal.ofReal |∫ x, f x ∂μ| ≤ ∫⁻ x, .ofReal |f x| ∂μ := by
  have h := enorm_integral_le_lintegral_enorm (μ := μ) f
  simpa only [Real.enorm_eq_ofReal_abs] using h

/-- **Proposition 17.6(ii)** for one rate, with the exponent `|E| + 51`. -/
theorem exists_gradient_le : ∃ A : ℝ → ℝ, ∀ {c₁ D E Rmax T κ R r s : ℝ} {J : JunctionConstants} {M : ObsModel} {h b' : M.Fld} {x₀ : TorusSite M.N} {u V : M.Fld → M.Fld},
    Data c₁ D E J M Rmax T κ R r h b' x₀ → A c₁ ≤ D → M.length (.ofReal T) κ ≤ s → s ≤ R → Measurable u →
      V ∈ ({M.slowGrad (.ofReal R) h κ (M.smooth r *ᵥ b'), M.flux (.ofReal R) h κ (M.smooth r *ᵥ b')} : Set (M.Fld → M.Fld)) →
      (M.weightedSq R h x₀ s u < ⊤ → Integrable (fun k => u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s V k - (M.invMob (.ofReal T) κ)⁻¹ • (M.smooth r *ᵥ b')))) (M.obsLaw s (.ofReal R) h)) ∧
      .ofReal |∫ k, u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s V k - (M.invMob (.ofReal T) κ)⁻¹ • (M.smooth r *ᵥ b'))) ∂M.obsLaw s (.ofReal R) h| ≤
        .ofReal (J.Λ ^ (|E| + 51) * (M.length (.ofReal T) κ / s) ^ junctionC₃ * √(starNormSq (c₁ / 8) R x₀ b') / M.invMob (.ofReal T) κ) * M.weightedSq R h x₀ s u ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA⟩ := exists_flux_le
  refine ⟨A, ?_⟩
  intro c₁ D E Rmax T κ R r s J M h b' x₀ u V X hAD hs hsR hu hV
  have I := X.inputs
  have P := X.rate
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hΛ := I.Λ_ge'
  have hΛ0 : 0 < J.Λ := by linarith
  have hα := alpha_mem hM
  have hcrude := X.crude hs hsR hu hV
  set ℓ := M.length (.ofReal T) κ with hℓ
  set a := M.invMob (.ofReal T) κ with ha
  set S := starNormSq (c₁ / 8) R x₀ b' with hSd
  set b := M.smooth r *ᵥ b' with hb
  set W := M.weightedSq R h x₀ s u with hW
  have hℓ0 : 0 < ℓ := by linarith [P.len_ge]
  have hs' : 0 < s := by linarith
  have ha0 : 0 < a := by linarith [P.one_le_invMob]
  have hSn : 0 ≤ S := starNormSq_nonneg _ _ _ _
  -- measurability
  have mV : Measurable (M.condGrad s V) := by
    rcases hV with rfl | rfl
    · exact measurable_condSlow hM hs'
    · exact measurable_condFlux hM hs'
  have mq : Measurable fun k => u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s V k - a⁻¹ • b)) := by
    have m1 (x : TorusSite M.N) : Measurable fun k => u k x := (measurable_pi_apply x).comp hu
    have m2 (x : TorusSite M.N) : Measurable fun k => M.condGrad s V k x := (measurable_pi_apply x).comp mV
    exact Finset.measurable_sum _ fun x _ => (m1 x).mul (Finset.measurable_sum _ fun y _ => ((m2 y).sub_const _).const_mul _)
  refine ⟨fun hfin => ⟨mq.aestronglyMeasurable, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt ?_ (hcrude.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne)))
    simp only [Real.enorm_eq_ofReal_abs]
    exact le_rfl
  set y := ℓ / s with hy
  have hy0 : 0 < y := div_pos hℓ0 hs'
  have hy1 : y ≤ 1 := (div_le_one hs').2 hs
  have hc₃ : junctionC₃ = 1 / 400 := rfl
  have hyc : 0 < y ^ junctionC₃ := rpow_pos_of_pos hy0 _
  have hΛE : 0 < J.Λ ^ (|E| + 51) := rpow_pos_of_pos hΛ0 _
  have hrw : J.Λ ^ (|E| + 51) * y ^ junctionC₃ * √S / a = J.Λ ^ (|E| + 51) * y ^ junctionC₃ * (√S / a) := by ring
  have hpow (n : ℕ) (hn : n ≤ 50) : J.Λ ^ n ≤ J.Λ ^ (|E| + 50) := by
    rw [← rpow_natCast]
    refine rpow_le_rpow_of_exponent_le (by linarith) ?_
    have : (n : ℝ) ≤ 50 := by exact_mod_cast hn
    linarith [abs_nonneg E]
  have hstep : J.Λ ^ (|E| + 50) * J.Λ = J.Λ ^ (|E| + 51) := by
    rw [← rpow_add_one hΛ0.ne']
    congr 1
    ring
  rw [hrw]
  by_cases hfin : W < ⊤
  swap
  · -- the case `𝒲 = ∞`
    have hWtop : W = ⊤ := not_lt_top_iff.1 hfin
    rcases hSn.eq_or_lt with h0 | h0
    · refine (abs_integral_le _).trans (hcrude.trans ?_)
      simp [← h0]
    · rw [hWtop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
  by_cases hsmall : s ≤ J.Λ ^ 30 * ℓ
  · -- short lengths
    refine (abs_integral_le _).trans (hcrude.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))) le_rfl))
    have h1 : (J.Λ ^ 30)⁻¹ ≤ y := by
      rw [hy, inv_eq_one_div, div_le_div_iff₀ (by positivity) hs']
      linarith
    have h2 : J.Λ⁻¹ ≤ y ^ junctionC₃ := by
      calc J.Λ⁻¹ = J.Λ ^ (-1 : ℝ) := (rpow_neg_one _).symm
        _ ≤ J.Λ ^ (-(30 : ℝ) * junctionC₃) := rpow_le_rpow_of_exponent_le (by linarith) (by rw [hc₃]; norm_num)
        _ = ((J.Λ ^ 30)⁻¹) ^ junctionC₃ := by
            rw [rpow_mul hΛ0.le, rpow_neg hΛ0.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, rpow_natCast]
        _ ≤ _ := rpow_le_rpow (by positivity) h1 (by rw [hc₃]; norm_num)
    calc J.Λ ^ 25 ≤ J.Λ ^ (|E| + 50) := hpow 25 (by norm_num)
      _ = J.Λ ^ (|E| + 51) * J.Λ⁻¹ := by rw [← hstep, mul_inv_cancel_right₀ hΛ0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hΛE.le
  · -- long lengths
    have hlong := (not_le.1 hsmall).le
    obtain ⟨t, ρ, hS⟩ := exists_short (α := M.α) hα.2 hℓ0 hs
    have ht0 : 0 < t := by linarith [hS.one_le]
    have ht : J.Λ ≤ t := by
      refine le_of_pow_le_pow_left₀ (n := 30) (by norm_num) ht0.le (le_of_mul_le_mul_right ?_ hℓ0)
      rw [hS.pow_eq]
      exact hlong
    have hflux := hA X hAD hS ht hsR hu hfin
    have hty : t ^ (-(M.α / 20)) ≤ y ^ junctionC₃ := by
      have e : y = t ^ (-30 : ℝ) := by
        rw [hy, ← hS.pow_eq, rpow_neg ht0.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, rpow_natCast]
        field_simp
      rw [e, ← rpow_mul ht0.le, hc₃]
      exact rpow_le_rpow_of_exponent_le hS.one_le (by linarith [hα.1])
    have hF : .ofReal |∫ k, u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.flux (.ofReal R) h κ b) k - a⁻¹ • b)) ∂M.obsLaw s (.ofReal R) h| ≤ .ofReal (J.Λ ^ (|E| + 50) * y ^ junctionC₃ * (√S / a)) * W ^ (1 / 2 : ℝ) := by
      refine hflux.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul ?_ hty (rpow_pos_of_pos ht0 _).le (rpow_pos_of_pos hΛ0 _).le) (by positivity))) le_rfl)
      exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rcases hV with rfl | rfl
    · -- the gradient
      have hdef := X.crude_defect hs hsR hu
      have iF : Integrable (fun k => u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.flux (.ofReal R) h κ b) k - a⁻¹ • b))) (M.obsLaw s (.ofReal R) h) := by
        have m1 (x : TorusSite M.N) : Measurable fun k => u k x := (measurable_pi_apply x).comp hu
        have m2 (x : TorusSite M.N) : Measurable fun k => M.condGrad s (M.flux (.ofReal R) h κ b) k x := (measurable_pi_apply x).comp (measurable_condFlux hM hs')
        refine ⟨(Finset.measurable_sum _ fun x _ => (m1 x).mul (Finset.measurable_sum _ fun y _ => ((m2 y).sub_const _).const_mul _)).aestronglyMeasurable, ?_⟩
        refine lt_of_le_of_lt ?_ ((X.crude hs hsR hu (Set.mem_insert_of_mem _ rfl)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne)))
        simp only [Real.enorm_eq_ofReal_abs]
        exact le_rfl
      set d : M.Fld → ℝ := fun k => u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.slowGrad (.ofReal R) h κ b) k - M.condGrad s (M.flux (.ofReal R) h κ b) k)) with hd
      have e (k : M.Fld) : u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.slowGrad (.ofReal R) h κ b) k - a⁻¹ • b)) = u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.flux (.ofReal R) h κ b) k - a⁻¹ • b)) + d k := by
        rw [hd, ← dotProduct_add, ← Matrix.mulVec_add]
        congr 2
        abel
      have md : Measurable d := by
        have m1 (x : TorusSite M.N) : Measurable fun k => u k x := (measurable_pi_apply x).comp hu
        have m2 (x : TorusSite M.N) : Measurable fun k => M.condGrad s (M.flux (.ofReal R) h κ b) k x := (measurable_pi_apply x).comp (measurable_condFlux hM hs')
        have m3 (x : TorusSite M.N) : Measurable fun k => M.condGrad s (M.slowGrad (.ofReal R) h κ b) k x := (measurable_pi_apply x).comp mV
        exact Finset.measurable_sum _ fun x _ => (m1 x).mul (Finset.measurable_sum _ fun y _ => ((m3 y).sub (m2 y)).const_mul _)
      have iD : Integrable d (M.obsLaw s (.ofReal R) h) := by
        refine ⟨md.aestronglyMeasurable, lt_of_le_of_lt ?_ (hdef.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne)))⟩
        simp only [Real.enorm_eq_ofReal_abs]
        exact le_rfl
      have hD : .ofReal |∫ k, d k ∂M.obsLaw s (.ofReal R) h| ≤ .ofReal (J.Λ ^ (|E| + 50) * y ^ junctionC₃ * (√S / a)) * W ^ (1 / 2 : ℝ) := by
        refine (abs_integral_le _).trans (hdef.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul (hpow 25 (by norm_num)) ?_ (by positivity) (rpow_pos_of_pos hΛ0 _).le) (by positivity))) le_rfl))
        calc (M.s₀ / s) ^ M.α ≤ y ^ M.α := rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith [P.len_ge]) hs'.le) (by linarith [hα.1])
          _ ≤ _ := rpow_le_rpow_of_exponent_ge hy0 hy1 (by rw [hc₃]; linarith [hα.1])
      simp only [e]
      rw [integral_add iF iD]
      have hB0 : 0 ≤ J.Λ ^ (|E| + 50) * y ^ junctionC₃ * (√S / a) := by positivity
      calc _ ≤ .ofReal |∫ k, u k ⬝ᵥ (M.smooth s *ᵥ (M.condGrad s (M.flux (.ofReal R) h κ b) k - a⁻¹ • b)) ∂M.obsLaw s (.ofReal R) h| + .ofReal |∫ k, d k ∂M.obsLaw s (.ofReal R) h| := by
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
        _ ≤ .ofReal (J.Λ ^ (|E| + 50) * y ^ junctionC₃ * (√S / a) + J.Λ ^ (|E| + 50) * y ^ junctionC₃ * (√S / a)) * W ^ (1 / 2 : ℝ) := by
            rw [ENNReal.ofReal_add hB0 hB0, add_mul]
            exact add_le_add hF hD
        _ ≤ _ := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            rw [← hstep]
            calc _ = J.Λ ^ (|E| + 50) * y ^ junctionC₃ * (√S / a) * 2 := by ring
              _ ≤ J.Λ ^ (|E| + 50) * y ^ junctionC₃ * (√S / a) * J.Λ := mul_le_mul_of_nonneg_left (by linarith) hB0
              _ = _ := by ring
    · -- the flux
      refine hF.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      have : J.Λ ^ (|E| + 50) ≤ J.Λ ^ (|E| + 51) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      gcongr

end Phi44Eps.Proofs.Sharp
