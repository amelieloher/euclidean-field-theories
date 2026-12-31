module

public import Phi44Eps.Proofs.S17.Sharp.Crude
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Order.Rate
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sharp.Gradient
import Phi44Eps.Proofs.S17.Sharp.Response
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S17.Sharp.Visible

/-!
# The fast part

Paper `paper/phi44eps.tex`, Step 4 of the proof of Proposition 17.6, lines 7264–7272. Part (ii) for the flux, with `s = r'` and `u = b̂`, gives `|Γ_{κ₁}^{R,h}[b] - ℓ₁^α |b|²| ≤ Λ^C (ℓ₁/r')^{c₃} ℓ₁^α |b̂|_*²` for both rates
`κ₁` (`exists_response_sub_le`), and (e.obs.half) for the bases `(R,h)` and `(T,0)` gives part (iii) (`exists_fast_le`).
-/

public section

open MeasureTheory Real
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

/-- **The response of `b`** (line 7266). -/
theorem exists_response_sub_le : ∃ A : ℝ → ℝ, ∀ {c₁ D E Rmax T κ R r : ℝ} {J : JunctionConstants} {M : ObsModel} {h b' : M.Fld} {x₀ : TorusSite M.N}, Data c₁ D E J M Rmax T κ R r h b' x₀ → A c₁ ≤ D →
    |M.response (.ofReal R) h κ (M.smooth r *ᵥ b') (M.smooth r *ᵥ b') - M.length (.ofReal T) κ ^ M.α * sqNorm (M.smooth r *ᵥ b')| ≤
      J.Λ ^ (|E| + 52) * (M.length (.ofReal T) κ / r) ^ junctionC₃ * (M.length (.ofReal T) κ ^ M.α * starNormSq (c₁ / 8) R x₀ b') := by
  obtain ⟨A, hA⟩ := exists_gradient_le
  refine ⟨A, ?_⟩
  intro c₁ D E Rmax T κ R r J M h b' x₀ X hAD
  have I := X.inputs
  have P := X.rate
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hΛ := I.Λ_ge'
  have hΛ0 : 0 < J.Λ := by linarith
  have hD := X.one_le
  have hκ := P.rate_pos
  have hr4 : 4 * M.s₀ ≤ r := P.len_ge.trans P.len_le_r
  have hr0 : 0 < r := by linarith
  have hP := NoiseLayer.isProbabilityMeasure_obsLaw hM r (.ofReal R) h
  obtain ⟨h1, h2⟩ := hA X hAD P.len_le_r P.r_le_R (measurable_const (a := b')) (Set.mem_insert_of_mem _ rfl)
  have hW := weightedSq_const_le (h := h) I hr4 P.r_le_R (P.R_le.trans P.T_le) X.size_le b'
  set b := M.smooth r *ᵥ b' with hb
  set a := M.invMob (.ofReal T) κ with ha
  set S := starNormSq (c₁ / 8) R x₀ b' with hSd
  set ℓ := M.length (.ofReal T) κ with hℓ
  have hℓ0 : 0 < ℓ := by linarith [P.len_ge]
  have ha0 : 0 < a := by linarith [P.one_le_invMob]
  have hS : 0 ≤ S := starNormSq_nonneg _ _ _ _
  have hinv : a⁻¹ = κ * ℓ ^ M.α := P.invMob_eq
  have h1 := h1 (hW.trans_lt ENNReal.ofReal_lt_top)
  set q : M.Fld → ℝ := fun k => b' ⬝ᵥ (M.smooth r *ᵥ (M.condGrad r (M.flux (.ofReal R) h κ b) k - a⁻¹ • b)) with hq
  have e1 (k : M.Fld) : b ⬝ᵥ M.condGrad r (M.flux (.ofReal R) h κ b) k = q k + a⁻¹ * sqNorm b := by
    have e : a⁻¹ * sqNorm b = b ⬝ᵥ (a⁻¹ • b) := by
      rw [dotProduct_smul, smul_eq_mul]
      simp only [sqNorm, dotProduct, sq]
    simp only [hq]
    rw [e, ← SmoothGrad.smooth_dotProduct, ← hb, dotProduct_sub, sub_add_cancel]
  have e2 := integral_condFlux (h := h) (b := b) hM (P.len_ge.trans P.len_le_R) hκ (by linarith : M.s₀ ≤ r) P.r_le_R b
  simp only [e1] at e2
  rw [integral_add h1 (integrable_const _), integral_const, probReal_univ, one_smul] at e2
  have h3 : |∫ k, q k ∂M.obsLaw r (.ofReal R) h| ≤ J.Λ ^ (|E| + 51) * (ℓ / r) ^ junctionC₃ * √S / a * √(D * J.Λ * S) := by
    have h4 := h2.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hW (by norm_num)))
    rw [← NoiseLayer.ofReal_sqrt, ← ENNReal.ofReal_mul (by positivity)] at h4
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  have h5 : √(D * J.Λ * S) ≤ J.Λ * √S := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (?_ : D * J.Λ ≤ J.Λ ^ 2) hS)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΛ0.le])
    rw [sq]
    exact mul_le_mul_of_nonneg_right I.Λ_ge hΛ0.le
  have hΛE : J.Λ ^ (|E| + 51) * J.Λ = J.Λ ^ (|E| + 52) := by
    rw [← rpow_add_one hΛ0.ne']
    congr 1
    ring
  have h6 : κ * |M.response (.ofReal R) h κ b b - ℓ ^ M.α * sqNorm b| ≤ κ * (J.Λ ^ (|E| + 52) * (ℓ / r) ^ junctionC₃ * (ℓ ^ M.α * S)) := by
    calc _ = |∫ k, q k ∂M.obsLaw r (.ofReal R) h| := by
          rw [← abs_of_pos hκ, ← abs_mul, abs_of_pos hκ, mul_sub, ← e2, hinv]
          congr 1
          ring
      _ ≤ J.Λ ^ (|E| + 51) * (ℓ / r) ^ junctionC₃ * √S / a * (J.Λ * √S) := h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
      _ = J.Λ ^ (|E| + 51) * J.Λ * (ℓ / r) ^ junctionC₃ * a⁻¹ * (√S * √S) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hS, hinv, hΛE]; ring
  exact le_of_mul_le_mul_left h6 hκ

/-- **Proposition 17.6(iii)** with the exponent `|E| + 53`. -/
theorem exists_fast_le : ∃ A : ℝ → ℝ, ∀ {c₁ D E Rmax T κ : ℝ} {J : JunctionConstants} {M : ObsModel} {h b' : M.Fld} {x₀ : TorusSite M.N}, A c₁ ≤ D → M.IsGoodRate J T (κ / 2) →
    (∀ κ₁ ∈ ({κ, κ / 2} : Set ℝ), Data c₁ D E J M Rmax T κ₁ (M.farLength J T κ) (M.midLength J T κ) h b' x₀) →
      Integrable (fun η => M.fast (.ofReal (M.farLength J T κ)) h κ (M.smooth (M.midLength J T κ) *ᵥ b') η ^ 2) (M.etaLaw (.ofReal (M.farLength J T κ)) h) ∧
      ∫ η, M.fast (.ofReal (M.farLength J T κ)) h κ (M.smooth (M.midLength J T κ) *ᵥ b') η ^ 2 ∂M.etaLaw (.ofReal (M.farLength J T κ)) h ≤
        J.Λ ^ (|E| + 53 - junctionC₃ * J.k / 2) * M.length (.ofReal T) κ ^ M.α * starNormSq (c₁ / 8) (M.farLength J T κ) x₀ b' := by
  obtain ⟨A, hA⟩ := exists_response_sub_le
  refine ⟨A, ?_⟩
  intro c₁ D E Rmax T κ J M h b' x₀ hAD hg HX
  have X₁ := HX κ (Set.mem_insert _ _)
  have X₂ := HX (κ / 2) (Set.mem_insert_of_mem _ rfl)
  have I := X₁.inputs
  have P := X₁.rate
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hΛ := I.Λ_ge'
  have hΛ0 : 0 < J.Λ := by linarith
  have hκ := P.rate_pos
  have hk := I.k_ge
  have g₁ := hA X₁ hAD
  have g₂ := hA X₂ hAD
  obtain ⟨p1, p2, p3⟩ := len_half_le I P.T_le hg
  have hr : M.midLength J T κ = J.Λ ^ (J.k / 2) * M.length (.ofReal T) κ := by
    have h0 : 0 < M.length (.ofReal T) κ := by linarith [P.len_ge]
    have e : J.Λ ^ J.k = J.Λ ^ (J.k / 2) * J.Λ ^ (J.k / 2) := by rw [← rpow_add hΛ0, add_halves]
    rw [ObsModel.midLength, ObsModel.farLength, e, show M.length (.ofReal T) κ * (J.Λ ^ (J.k / 2) * J.Λ ^ (J.k / 2) * M.length (.ofReal T) κ) = (J.Λ ^ (J.k / 2) * M.length (.ofReal T) κ) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  set R := M.farLength J T κ with hR
  set r := M.midLength J T κ with hrd
  set b := M.smooth r *ᵥ b' with hb
  set S := starNormSq (c₁ / 8) R x₀ b' with hSd
  set ℓ := M.length (.ofReal T) κ with hℓ
  set ℓ₂ := M.length (.ofReal T) (κ / 2) with hℓ₂
  have hℓ4 : 4 * M.s₀ ≤ ℓ := P.len_ge
  have hℓ0 : 0 < ℓ := by linarith
  have hS : 0 ≤ S := starNormSq_nonneg _ _ _ _
  have hR4 : 4 * M.s₀ ≤ R := hℓ4.trans P.len_le_R
  have hB : M.IsBase (.ofReal R) h := ObsResponse.isBase_ofReal hM (by linarith) h
  have hB₀ : M.IsBase (.ofReal T) 0 := ObsResponse.isBase_ofReal hM (by linarith [P.R_le]) 0
  refine ⟨(ObsResponse.memLp_fast hM hB κ b).integrable_sq, ?_⟩
  have hbS : sqNorm b ≤ S := (sqNorm_smooth_le M r b').trans (sqNorm_le_star (by linarith [X₁.c₁_pos]) (by linarith) x₀ b')
  have hb0 : 0 ≤ sqNorm b := sqNorm_nonneg b
  have hc₃ : junctionC₃ = 1 / 400 := rfl
  set q := J.Λ ^ (-(junctionC₃ * J.k / 2)) with hq
  have hq0 : 0 < q := rpow_pos_of_pos hΛ0 _
  have hα : 0 < ℓ ^ M.α := rpow_pos_of_pos hℓ0 _
  have hΛk : 0 < J.Λ ^ (J.k / 2) := rpow_pos_of_pos hΛ0 _
  set X := J.Λ ^ (|E| + 52) with hX
  have hX1 : 1 ≤ X := one_le_rpow (by linarith) (by linarith [abs_nonneg E])
  -- the small factor for both lengths
  have key {ℓ₁ : ℝ} (h1 : 0 < ℓ₁) (h2 : ℓ₁ ≤ 2 * ℓ) : (ℓ₁ / r) ^ junctionC₃ ≤ 2 * q := by
    have h3 : ℓ₁ / r ≤ 2 * J.Λ ^ (-(J.k / 2)) := by
      rw [hr, rpow_neg hΛ0.le, div_le_iff₀ (by positivity)]
      calc ℓ₁ ≤ 2 * ℓ := h2
        _ = _ := by field_simp
    calc _ ≤ (2 * J.Λ ^ (-(J.k / 2))) ^ junctionC₃ := rpow_le_rpow (by rw [hr]; positivity) h3 (by rw [hc₃]; norm_num)
      _ = 2 ^ junctionC₃ * q := by
          rw [mul_rpow zero_le_two (rpow_pos_of_pos hΛ0 _).le, ← rpow_mul hΛ0.le, hq]
          congr 2
          ring
      _ ≤ 2 * q := by
          refine mul_le_mul_of_nonneg_right ?_ hq0.le
          calc (2 : ℝ) ^ junctionC₃ ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by rw [hc₃]; norm_num)
            _ = 2 := rpow_one 2
  have k₁ : |M.response (.ofReal R) h κ b b - ℓ ^ M.α * sqNorm b| ≤ 2 * X * q * (ℓ ^ M.α * S) := by
    refine g₁.trans ?_
    have := key hℓ0 (by linarith)
    calc _ ≤ X * (2 * q) * (ℓ ^ M.α * S) := by gcongr
      _ = _ := by ring
  have k₂ : |M.response (.ofReal R) h (κ / 2) b b - ℓ₂ ^ M.α * sqNorm b| ≤ 4 * X * q * (ℓ ^ M.α * S) := by
    refine g₂.trans ?_
    have := key (hℓ0.trans_le p1) p2
    have hℓ₂α : 0 ≤ ℓ₂ ^ M.α := rpow_nonneg (hℓ0.trans_le p1).le _
    calc _ ≤ X * (2 * q) * (2 * ℓ ^ M.α * S) := by gcongr
      _ = _ := by ring
  -- the slope at the rate `κ/2`
  have hT4 : ENNReal.ofReal (4 * M.s₀) ≤ .ofReal T := ENNReal.ofReal_le_ofReal (hR4.trans P.R_le)
  have s1 := lengthSlopes M hM _ hT4 κ hκ
  have s2 := lengthSlopes M hM _ hT4 (κ / 2) (by linarith)
  have hslope : 2 * ℓ ^ M.α - ℓ₂ ^ M.α ≤ 2 * q * ℓ ^ M.α := by
    have h1 := ((responseRate M hM (.ofReal T) 0 hB₀ (zeroWave M.N)).1 κ hκ).2.2.2.1
    have h2 : ∫ η, M.fast (.ofReal T) 0 (κ / 2) (zeroWave M.N) η ^ 2 ∂M.etaLaw (.ofReal T) 0 = M.slope (.ofReal T) (κ / 2) * ℓ₂ ^ M.α := by
      rw [hℓ₂, s2.2.1, ObsModel.slope, div_mul_cancel₀]
      rw [← s2.2.1]
      exact (rpow_pos_of_pos s2.1 _).ne'
    rw [h2] at h1
    have h3 : 2 * ℓ ^ M.α - ℓ₂ ^ M.α ≤ M.slope (.ofReal T) (κ / 2) * ℓ₂ ^ M.α := by
      have e₁ : ℓ ^ M.α = M.zeroResponse (.ofReal T) κ := s1.2.1
      have e₂ : ℓ₂ ^ M.α = M.zeroResponse (.ofReal T) (κ / 2) := s2.2.1
      calc _ = 2 * M.zeroResponse (.ofReal T) κ - M.zeroResponse (.ofReal T) (κ / 2) := by rw [e₁, e₂]
        _ ≤ _ := h1
    have h4 : M.slope (.ofReal T) (κ / 2) ≤ q := hg.slope_le.trans (rpow_le_rpow_of_exponent_le (by linarith) (by rw [hc₃]; linarith))
    calc _ ≤ M.slope (.ofReal T) (κ / 2) * ℓ₂ ^ M.α := h3
      _ ≤ q * (2 * ℓ ^ M.α) := mul_le_mul h4 p3 (rpow_nonneg s2.1.le _) hq0.le
      _ = _ := by ring
  have hY := ((responseRate M hM (.ofReal R) h hB b).1 κ hκ).2.2.1
  have hq' : J.Λ ^ (|E| + 53 - junctionC₃ * J.k / 2) = X * J.Λ * q := by
    rw [hX, hq, ← rpow_add_one hΛ0.ne', ← rpow_add hΛ0]
    congr 1
    ring
  have hZ : 0 ≤ q * (ℓ ^ M.α * S) := by positivity
  have hmain : (2 * ℓ ^ M.α - ℓ₂ ^ M.α) * sqNorm b ≤ 2 * (q * (ℓ ^ M.α * S)) := by
    calc _ ≤ 2 * q * ℓ ^ M.α * sqNorm b := mul_le_mul_of_nonneg_right hslope hb0
      _ ≤ 2 * q * ℓ ^ M.α * S := mul_le_mul_of_nonneg_left hbS (by positivity)
      _ = _ := by ring
  calc _ ≤ 2 * M.response (.ofReal R) h κ b b - M.response (.ofReal R) h (κ / 2) b b := hY
    _ ≤ (2 * ℓ ^ M.α - ℓ₂ ^ M.α) * sqNorm b + 2 * (2 * X * q * (ℓ ^ M.α * S)) + 4 * X * q * (ℓ ^ M.α * S) := by linarith [(abs_le.1 k₁).2, (abs_le.1 k₂).1]
    _ ≤ (2 + 8 * X) * (q * (ℓ ^ M.α * S)) := by linarith
    _ ≤ (X * J.Λ) * (q * (ℓ ^ M.α * S)) := mul_le_mul_of_nonneg_right (by nlinarith) hZ
    _ = _ := by rw [hq']; ring

end Phi44Eps.Proofs.Sharp
