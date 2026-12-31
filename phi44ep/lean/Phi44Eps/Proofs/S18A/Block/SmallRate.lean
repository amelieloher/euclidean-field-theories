module

public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S16.Cost.InvMobility
import Phi44Eps.Proofs.S16.CostDual.Main
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Order.Rate
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S18A.Block.Facts
import Phi44Eps.Proofs.S18A.Block.Means
import Phi44Eps.Proofs.S18A.Block.Mixture
import Phi44Eps.Proofs.S18A.Block.Rates
import Phi44Eps.Proofs.S18A.Diffusion.Prediction

/-!
# The rate of Step 3

Paper `paper/phi44eps.tex`, lines 7684–7700 (Step 3 of the proof of Proposition 18.1). For `κ = c₅/(N_R R^α)` the slow part of `X_v` is small, `E_R[U_v²] ≤ V/200²` (`slow_small`), so the length `ℓ_R(κ)` is comparable to `R`
(`length_facts`), and the fast part has a large pairing with a function `w` of the observation that has a large pairing with `f` (`fast_pairing`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

variable {c₁ A Rmax r R κ : ℝ} {M : ObsModel}

/-- The size at the source zero. -/
private theorem size_zero (M : ObsModel) (R : ℝ) (x : TorusSite M.N) : M.size R x 0 = 1 := by
  simp [ObsModel.size, obsSize]

/-- `E_R[U_v²] ≤ κ N_R R^{2α} |v̂|²` (line 7687). -/
theorem slow_small (I : ObsInputs c₁ A M Rmax) (hR4 : 4 * M.s₀ ≤ R) (hR : A * R ≤ Rmax) (hN : M.cost R ≠ ⊤) (hκ : 0 < κ) (hs : κ * (R ^ M.α * (M.cost R).toReal) * A ^ 2 ≤ 1 / 40000) :
    ∫ η, M.slow (.ofReal R) 0 κ (farWave M.N R) η ^ 2 ∂M.etaLaw (.ofReal R) 0 ≤ 1 / 40000 * farVar M R := by
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hsR : M.s₀ < R := by linarith
  have hb := MeanDeriv.isBase_ofReal hM hsR (0 : M.Fld)
  obtain ⟨hV, h1, -, -⟩ := I.wave_size hR4 hR
  have hv := (I.sizes R R hR4 le_rfl hR).1
  obtain ⟨w, hw⟩ : ∃ w, w = halfSmoothKernel M.N R := ⟨_, rfl⟩
  rw [← hw] at h1 hv
  have e1 : M.mobility (.ofReal R) *ᵥ farWave M.N R = M.smooth R *ᵥ (M.mobility (.ofReal R) *ᵥ w) := by
    have hc : Commute (M.smooth R) (M.mobility (.ofReal R)) := by
      rw [← MobilityBounds.heat_half M R]
      exact (MobilityBounds.isConv_heat _).commute (MobilityBounds.isConv_mobility _ _)
    rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc.eq]
  have h2 := (costLowerBound M hM R 0 hsR κ hκ (farWave M.N R)).1
  have h3 := CostBounds.costOf_smooth_le M hR0 0 (M.mobility (.ofReal R) *ᵥ w)
  rw [← e1] at h3
  have e2 : M.sizeNormSq R 0 (M.mobility (.ofReal R) *ᵥ w) = sqNorm (M.mobility (.ofReal R) *ᵥ w) := by simp only [ObsModel.sizeNormSq, size_zero, one_mul, sqNorm]
  have h4 : sqNorm (M.mobility (.ofReal R) *ᵥ w) ≤ sqNorm w := by
    refine (ObsForm.sqNorm_mobility_le hM hb w).trans ((ObsForm.mobility_form_le hM hb w).trans_eq ?_)
    simp only [sqNorm, dotProduct, pow_two]
  have hn (f : M.Fld) : 0 ≤ sqNorm f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRα := Real.rpow_nonneg hR0.le M.α
  have hN0 : 0 ≤ (M.cost R).toReal := ENNReal.toReal_nonneg
  have hR2 : R ^ (2 * M.α) = R ^ M.α * R ^ M.α := by rw [two_mul, Real.rpow_add hR0]
  have h5 : ENNReal.ofReal (∫ η, M.slow (.ofReal R) 0 κ (farWave M.N R) η ^ 2 ∂M.etaLaw (.ofReal R) 0) ≤ .ofReal (κ * ((M.cost R).toReal * (R ^ (2 * M.α) * sqNorm (M.mobility (.ofReal R) *ᵥ w)))) := by
    refine h2.trans ?_
    rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_mul hN0, ENNReal.ofReal_toReal hN, ← e2]
    exact mul_le_mul' le_rfl h3
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ.le (mul_nonneg hN0 (mul_nonneg (Real.rpow_nonneg hR0.le _) (hn _))))] at h5
  calc _ ≤ κ * ((M.cost R).toReal * (R ^ (2 * M.α) * sqNorm w)) := h5.trans (by gcongr)
    _ = κ * (R ^ M.α * (M.cost R).toReal) * (R ^ M.α * sqNorm w) := by rw [hR2]; ring
    _ ≤ κ * (R ^ M.α * (M.cost R).toReal) * (A ^ 2 * farVar M R) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = κ * (R ^ M.α * (M.cost R).toReal) * A ^ 2 * farVar M R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hV.le

/-- **The length of the rate is comparable to `R`** (e.exist.fast and line 7695). -/
theorem length_facts (I : ObsInputs c₁ A M Rmax) (hr : 4 * M.s₀ ≤ r) (hrR : r < R) (hR : A * R ≤ Rmax) (hδ : 2 * A ^ 6 * (r / R) ^ M.α ≤ (1 / 400 : ℝ) ^ 2) (hκ : 0 < κ)
    (hU : ∫ η, M.slow (.ofReal R) 0 κ (farWave M.N R) η ^ 2 ∂M.etaLaw (.ofReal R) 0 ≤ 1 / 40000 * farVar M R) :
    R / (2 * A ^ 2) ≤ M.length (.ofReal R) κ ∧ M.length (.ofReal R) κ ^ M.α ≤ A * R ^ M.α := by
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hR4 : 4 * M.s₀ ≤ R := by linarith
  have hA : 0 < A := one_pos.trans_le I.one_le
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < R by linarith) (0 : M.Fld)
  obtain ⟨hV, -, -, h1⟩ := I.wave_size hR4 hR
  obtain ⟨b1, b2, -, -⟩ := second_moments I hr hrR hR (by norm_num) hδ (by norm_num)
  obtain ⟨-, s2⟩ := CostDual.slow_identities hM hb hκ (farWave M.N R)
  rw [← CostDual.integral_centred_sq hM hb] at s2
  have hX : MemLp (M.centred (.ofReal R) 0 (farWave M.N R)) 2 (M.etaLaw (.ofReal R) 0) := ObsForm.memLp_centred hM (ObsForm.memLp_obs hM hb) _
  have h2 := (abs_le.1 (abs_integral_mul_le_of hX (ObsResponse.memLp_slow _ _ κ (farWave M.N R)) b2 hU)).2
  have h3 : √((1 + 1 / 400) ^ 2 * farVar M R) * √(1 / 40000 * farVar M R) ≤ 1 / 100 * farVar M R := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity)]
    nlinarith [mul_pos hV hV]
  have hΓ : 1 / 2 * farVar M R ≤ M.response (.ofReal R) 0 κ (farWave M.N R) (farWave M.N R) := by linarith
  have h4 := hΓ.trans (response_le_sqNorm hM hR4 hκ (farWave M.N R))
  obtain ⟨hℓ, hz, -⟩ := lengthSlopes M hM (.ofReal R) (ENNReal.ofReal_le_ofReal hR4) κ hκ
  have hα := (GoodRate.alpha_mem hM).1
  have hRα := Real.rpow_pos_of_pos hR0 M.α
  constructor
  · by_contra hcon
    have a1 : M.length (.ofReal R) κ ^ M.α < R ^ M.α / (2 * A ^ 2) := by
      refine (Real.rpow_lt_rpow hℓ.le (not_le.1 hcon) (by linarith)).trans_le ?_
      rw [Real.div_rpow hR0.le (by positivity)]
      refine div_le_div_of_nonneg_left hRα.le (by positivity) ?_
      have a2 : 1 ≤ 2 * A ^ 2 := by nlinarith [I.one_le]
      exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le a2 (by linarith))
    have hv : 0 < sqNorm (farWave M.N R) := by
      refine (Finset.sum_nonneg fun _ _ => sq_nonneg _ : 0 ≤ sqNorm (farWave M.N R)).lt_of_ne fun h => ?_
      have h' : sqNorm (farWave M.N R) = 0 := h.symm
      rw [h', mul_zero] at h4
      linarith
    have a3 := h4.trans_lt (mul_lt_mul_of_pos_right a1 hv)
    have a4 : R ^ M.α / (2 * A ^ 2) * sqNorm (farWave M.N R) ≤ 1 / 2 * farVar M R := by
      calc _ = 1 / (2 * A ^ 2) * (R ^ M.α * sqNorm (farWave M.N R)) := by ring
        _ ≤ 1 / (2 * A ^ 2) * (A ^ 2 * farVar M R) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    linarith
  · rw [hz]
    exact ((responseRate M hM (.ofReal R) 0 hb (zeroWave M.N)).1 κ hκ).2.2.2.2.2.trans (I.wave R hR4 (I.R_le hR0.le hR))

/-- **The pairing with the fast part** (e.exist.fast, line 7691). -/
theorem fast_pairing (I : ObsInputs c₁ A M Rmax) (hr : 4 * M.s₀ ≤ r) (hrR : r < R) (hR : A * R ≤ Rmax) (hδ : 2 * A ^ 6 * (r / R) ^ M.α ≤ (1 / 400 : ℝ) ^ 2)
    (hU : ∫ η, M.slow (.ofReal R) 0 κ (farWave M.N R) η ^ 2 ∂M.etaLaw (.ofReal R) 0 ≤ 1 / 40000 * farVar M R) {w : M.Fld → ℝ} (hw : MemLp w 2 (blockObsLaw M.N M.ε M.g M.lam r R))
    (hw2 : ∫ k, w k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ 1 / 8 * farVar M R) (hfw : 1 / 20 * farVar M R ≤ ∫ k, farPrediction M.N M.ε M.g M.lam r R k * w k ∂blockObsLaw M.N M.ε M.g M.lam r R) :
    1 / 40 * farVar M R ≤ ∫ k, w k * (∫ η, M.fast (.ofReal R) 0 κ (farWave M.N R) η ∂M.etaLaw (.ofReal r) k) ∂blockObsLaw M.N M.ε M.g M.lam r R := by
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have hsr : M.s₀ < r := by linarith
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hle : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hrR.le
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < R by linarith) (0 : M.Fld)
  obtain ⟨hV, -⟩ := I.wave_size (hr.trans hrR.le) hR
  obtain ⟨-, -, -, b4⟩ := second_moments I hr hrR hR (by norm_num) hδ (by norm_num)
  have hX : MemLp (M.centred (.ofReal R) 0 (farWave M.N R)) 2 (M.etaLaw (.ofReal R) 0) := ObsForm.memLp_centred hM (ObsForm.memLp_obs hM hb) _
  have hUL : MemLp (M.slow (.ofReal R) 0 κ (farWave M.N R)) 2 (M.etaLaw (.ofReal R) 0) := ObsResponse.memLp_slow _ _ _ _
  obtain ⟨x1, -⟩ := condMean_moments hM hsr hrR hX
  obtain ⟨u1, u2, -⟩ := condMean_moments hM hsr hrR hUL
  have hf := BlockDiffusion.memLp_farPrediction (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR (q := 2) (by norm_num)
  rw [← (BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR).2.2.1] at hf
  have hd := x1.sub hf
  have h1 := abs_integral_mul_le_of hd hw b4 hw2
  have h2 := abs_integral_mul_le_of u1 hw (u2.trans hU) hw2
  have h3 : √((1 / 400) ^ 2 * farVar M R) * √(1 / 8 * farVar M R) ≤ 1 / 400 * farVar M R := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity)]
    nlinarith [mul_pos hV hV]
  have h4 : √(1 / 40000 * farVar M R) * √(1 / 8 * farVar M R) ≤ 1 / 200 * farVar M R := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity)]
    nlinarith [mul_pos hV hV]
  have key : ∫ k, w k * (∫ η, M.fast (.ofReal R) 0 κ (farWave M.N R) η ∂M.etaLaw (.ofReal r) k) ∂blockObsLaw M.N M.ε M.g M.lam r R =
      ∫ k, farPrediction M.N M.ε M.g M.lam r R k * w k ∂blockObsLaw M.N M.ε M.g M.lam r R +
        ∫ k, ((∫ η, M.centred (.ofReal R) 0 (farWave M.N R) η ∂M.etaLaw (.ofReal r) k) - farPrediction M.N M.ε M.g M.lam r R k) * w k ∂blockObsLaw M.N M.ε M.g M.lam r R -
          ∫ k, (∫ η, M.slow (.ofReal R) 0 κ (farWave M.N R) η ∂M.etaLaw (.ofReal r) k) * w k ∂blockObsLaw M.N M.ε M.g M.lam r R := by
    have i1 : Integrable (fun k => farPrediction M.N M.ε M.g M.lam r R k * w k) (blockObsLaw M.N M.ε M.g M.lam r R) := hf.integrable_mul hw
    have i2 : Integrable (fun k => ((∫ η, M.centred (.ofReal R) 0 (farWave M.N R) η ∂M.etaLaw (.ofReal r) k) - farPrediction M.N M.ε M.g M.lam r R k) * w k) (blockObsLaw M.N M.ε M.g M.lam r R) := hd.integrable_mul hw
    have i3 : Integrable (fun k => (∫ η, M.slow (.ofReal R) 0 κ (farWave M.N R) η ∂M.etaLaw (.ofReal r) k) * w k) (blockObsLaw M.N M.ε M.g M.lam r R) := u1.integrable_mul hw
    have a1 := integral_sub (i1.add i2) i3
    simp only [Pi.add_apply] at a1
    rw [integral_add i1 i2] at a1
    rw [← a1]
    -- the means of the parts exist for almost every `k`
    obtain ⟨K, hK, hKe, hmix⟩ := ObsResponse.exists_etaKernel hM hsr.le
    have e : M.etaLaw (.ofReal R) 0 = K ∘ₘ blockObsLaw M.N M.ε M.g M.lam r R := hmix (.ofReal R) 0 hb.chain hle
    rw [e] at hX hUL
    refine integral_congr_ae ?_
    filter_upwards [ObsVariance.ae_memLp hX, ObsVariance.ae_memLp hUL] with k c1 c2
    have c3 := integral_sub (c1.integrable one_le_two) (c2.integrable one_le_two)
    rw [hKe] at c3
    rw [show ∫ η, M.fast (.ofReal R) 0 κ (farWave M.N R) η ∂M.etaLaw (.ofReal r) k = _ from c3]
    ring
  rw [key]
  have h5 := (abs_le.1 (h1.trans h3)).1
  have h6 := (abs_le.1 (h2.trans h4)).2
  simp only [Pi.sub_apply] at h5
  linarith

end Phi44Eps.Proofs.BlockCostProof
