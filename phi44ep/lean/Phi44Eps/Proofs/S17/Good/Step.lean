module

public import Phi44Eps.Proofs.S17.Good.Rates
public import Phi44Eps.Proofs.S17.Good.SatInputs
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S17.Good.Chain
import Phi44Eps.Proofs.S17.Good.Kernels
import Phi44Eps.Proofs.S17.Good.Mean
import Phi44Eps.Proofs.S17.Good.Near

/-!
# One step in the proof of Proposition 17.5

Paper `paper/phi44eps.tex`, lines 7130–7168. Let `D_ρ = E_T[Γ_κ^{ρ,h_ρ}[v₀]]` (`satMean`). For `ℓ ≤ ρ < R ≤ T` with `(ρ/ℓ)^{14} ≤ R/ℓ ≤ (ρ/ℓ)^{196}` the difference `D_R - D_ρ` is at most `C Λ^{14} (ρ/ℓ)^{-α/20} ℓ^α`
(`step_le`). By translation it is the difference for the pair `(1,b)` with `b = K_R(·,0)`. In a ball of radius `λ R` it is bounded by Lemma 17.4 with `r = s = R` (`mean_near_le`), and outside by the decay of `K_R Ξ_R K_R`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.GoodRate

/-- `D_ρ = E_T[Γ_κ^{ρ,h_ρ}[v₀]]`. -/
@[expose] noncomputable def satMean (M : ObsModel) (T κ ρ : ℝ) : ℝ := ∫ k, M.response (.ofReal ρ) k κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw ρ (.ofReal T) 0

variable {c₁ C₁ C₂ C₃ C₄ A Rmax T κ ρ R : ℝ} {J : JunctionConstants} {M : ObsModel}

section Step

variable (I : SatInputs c₁ C₁ C₂ C₃ C₄ J M Rmax) (B : Basics A J M) (F : Facts J M T κ) (hT : T ≤ Rmax) (hG : M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2)) (hℓρ : M.length (.ofReal T) κ ≤ ρ)
  (hρR : ρ < R) (hRT : R ≤ T)

include I B F hT hG hℓρ hρR hRT

/-- **One step**. -/
theorem step_le (hc : 0 < c₁) (hc1 : c₁ ≤ 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (h1 : (ρ / M.length (.ofReal T) κ) ^ 14 ≤ R / M.length (.ofReal T) κ)
    (h2 : R / M.length (.ofReal T) κ ≤ (ρ / M.length (.ofReal T) κ) ^ 196) :
    satMean M T κ R ≤ satMean M T κ ρ + 23521 ^ 9 * (C₁ * √(2 * C₂ * ((1 + 4 * C₄) * (Real.exp 1 * (512 * 6 ^ 3)))) * (1 + 1 / c₁) ^ 2 + C₃ * (512 * (6 / c₁) ^ 3)) * J.Λ ^ 14 *
      (ρ / M.length (.ofReal T) κ) ^ (-(M.α / 20)) * M.length (.ofReal T) κ ^ M.α := by
  have hM := B.adm
  have h0 := hM.s₀_pos
  have hs2 := B.two_le
  have hκ := F.rate_pos
  have hα := (alpha_mem hM).1
  have hα2 : M.α ≤ 31 / 20 := by
    rw [ObsModel.α, alphaExp]
    linarith [B.ε_le]
  obtain ⟨hℓ0, -, -⟩ := invMob_mul hM F.le_T hκ
  set ℓ := M.length (.ofReal T) κ with hℓd
  have hρ4 : 4 * M.s₀ ≤ ρ := F.le_length.trans hℓρ
  have hρ0 : 0 < ρ := by linarith
  have hR4 : 4 * M.s₀ ≤ R := hρ4.trans hρR.le
  have hR0 : 0 < R := hρ0.trans hρR
  have hRm := hRT.trans hT
  have ht : 1 ≤ ρ / ℓ := (one_le_div hℓ0).2 hℓρ
  have hθ : 1 ≤ R / ℓ := (one_le_div hℓ0).2 (hℓρ.trans hρR.le)
  have hW := Real.log_nonneg hθ
  set l := 1 + Real.log (R / ℓ) / c₁ with hl
  have hl1 : 1 ≤ l := by
    have : 0 ≤ Real.log (R / ℓ) / c₁ := by positivity
    linarith
  have hX : (ρ / ℓ) ^ (6 * M.α) * (ρ / R) ^ ((3 - M.α) / 2) ≤ 1 := by
    have h3 := weight_le_one hα2 ht h1
    rwa [div_div_div_cancel_right₀ hℓ0.ne'] at h3
  have hnear := mean_near_le I B F hT hG hℓρ hρR hRT hc hC₁ hC₂ hC₄ hX hl1
  -- the splitting of the constant function
  have hsplit {S : ℝ} (hS : 4 * M.s₀ ≤ S) (hST : S ≤ T) : satMean M T κ S =
      ∫ k, M.response (.ofReal S) k κ (M.smooth R *ᵥ ball M (l * R)) (heatWave M R) ∂M.obsLaw S (.ofReal T) 0 +
        ∫ k, M.response (.ofReal S) k κ (M.smooth R *ᵥ (1 - ball M (l * R))) (heatWave M R) ∂M.obsLaw S (.ofReal T) 0 := by
    have hB := zeroBase hM hS hST hκ
    have h3 := integral_response_one hM hS hST hκ (heatWave M R)
    rw [sum_heatWave, one_mul] at h3
    rw [satMean, ← h3, ← integral_add (integrable_response hM hB hS (ENNReal.ofReal_le_ofReal hST) hκ _ _) (integrable_response hM hB hS (ENNReal.ofReal_le_ofReal hST) hκ _ _)]
    refine integral_congr_ae (.of_forall fun k => ?_)
    have hbk := (FastPart.isLongBase hM hS k).base
    beta_reduce
    rw [ObsForm.response_eq_responseMat hM hbk, ObsForm.response_eq_responseMat hM hbk, ObsForm.response_eq_responseMat hM hbk, ← add_dotProduct, smooth_ball_add]
  have hw : (0 : M.Fld) ≤ 1 - ball M (l * R) := fun x => sub_nonneg.2 (ball_mem (l * R) x).2
  have hfarρ : 0 ≤ ∫ k, M.response (.ofReal ρ) k κ (M.smooth R *ᵥ (1 - ball M (l * R))) (heatWave M R) ∂M.obsLaw ρ (.ofReal T) 0 :=
    integral_nonneg fun k => response_nonneg_of_nonneg hM (FastPart.isLongBase hM hρ4 k) hκ (smooth_mulVec_nonneg hw) heatWave_nonneg
  have hfarR : ∫ k, M.response (.ofReal R) k κ (M.smooth R *ᵥ (1 - ball M (l * R))) (heatWave M R) ∂M.obsLaw R (.ofReal T) 0 ≤ C₃ * (512 * (6 / c₁) ^ 3) * R ^ M.α * Real.exp (-(3 * c₁ * l)) := by
    have hμ : IsProbabilityMeasure (M.obsLaw R (.ofReal T) 0) := NoiseLayer.isProbabilityMeasure_obsLaw hM R _ 0
    have h3 := integral_mono (integrable_response hM (zeroBase hM hR4 hRT hκ) hR4 (ENNReal.ofReal_le_ofReal hRT) hκ (M.smooth R *ᵥ (1 - ball M (l * R))) (heatWave M R)) (integrable_const _)
      fun k => far_le hc hc1 hC₃.le hM (by linarith) (FastPart.isLongBase hM hR4 k) hκ (I.cov R (by linarith) hRm) (l * R)
    rw [integral_const, probReal_univ, one_smul] at h3
    refine h3.trans_eq ?_
    congr 3
    field_simp
  have hscal := step_scalar_le (C₁ := C₁) (C₃ := C₃ * (512 * (6 / c₁) ^ 3)) (Q := 2 * C₂ * ((1 + 4 * C₄) * (Real.exp 1 * (512 * 6 ^ 3)))) hα hα2 ht h1 h2 B.one_le hc hC₁.le (by positivity) (by positivity)
  rw [← hl] at hscal
  have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ0 _
  have e1 : R ^ M.α = ℓ ^ M.α * (R / ℓ) ^ M.α := by rw [← Real.mul_rpow hℓ0.le (by positivity), mul_div_cancel₀ _ hℓ0.ne']
  have e2 : (ℓ / ρ) ^ (M.α / 10) = (ρ / ℓ) ^ (-(M.α / 10)) := by rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [stepFactor, ← hℓd, e2] at hnear
  rw [e1] at hfarR
  rw [hsplit hR4 hRT, hsplit hρ4 (hρR.le.trans hRT)]
  have h5 := mul_le_mul_of_nonneg_left hscal hℓα.le
  linarith

end Step

end Phi44Eps.Proofs.GoodRate
