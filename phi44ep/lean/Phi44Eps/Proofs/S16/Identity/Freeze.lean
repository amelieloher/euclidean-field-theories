module

public import Phi44Eps.Statements.S16.Identity
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Identity.Noise
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Tower

/-!
# Freezing the observation

Paper `paper/phi44eps.tex`, Corollary 16.5 (line 6361). For `b = v` and `κ' = κ` the two-scale identity says that `κ` times the difference of the responses is `I_mob - I_noise`. The noise term is at most
`E[(Y'_v)²]^{1/2} (2 d_ρ 𝒟_{R,h}(U_v))^{1/2}` (e.obs.bessel, line 6373; `abs_noiseTerm_le`), by the inequality of Cauchy and Schwarz for the law of the pair `(h_ρ,η)`. The second moment of `Y'_v` and the energies are bounded
by the responses, and the mean of the response for `(ρ,h_ρ)` is at most the response for `(R,h)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace TwoScale

open ObsForm ObsResponse

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- **The bound of the noise term** (e.obs.bessel, line 6373), with `Γ_{κ'}` in place of the second moment of `Y'_v`. -/
theorem abs_noiseTerm_le (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hρR : .ofReal ρ < R) {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ') (b v : M.Fld)
    (hΓ : Integrable (fun k => M.response (.ofReal ρ) k κ' v v) (M.obsLaw ρ R h)) :
    |M.noiseTerm ρ R h κ' (fun _ => v) (M.slowGrad R h κ b)| ≤ √(∫ k, M.response (.ofReal ρ) k κ' v v ∂M.obsLaw ρ R h) * √(2 * M.d ρ * M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b)) := by
  have h0 := hM.s₀_pos
  obtain ⟨hP, ν, hνM, hν, hmix⟩ := exists_kernel hM hb hρ hρR
  obtain ⟨Y, W, hY, -, eY, -⟩ := exists_joint hM hρ hκ' (v := fun _ => v) measurable_const hν (m := M.obsLaw ρ R h) (integrable_const _)
  obtain ⟨hZ, hZ'⟩ := memLp_hatNoise hM hb (by linarith) hρR hν (measurable_slowGrad R h κ b) (memLp_gradient hM (slow_hasGradient hM hb hκ b))
  have e := (tower_of hν hP (f := M.noiseIntegrand ρ R h κ' (fun _ => v) (M.slowGrad R h κ b)) (hY.integrable_mul hZ) fun k => by
    filter_upwards [eY k] with η h1
    rw [ObsModel.noiseIntegrand, h1]
    rfl).2
  rw [ObsModel.noiseTerm, e]
  refine (abs_integral_mul_le hY hZ).trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt hZ') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨-, h2, h3⟩ := tower hY.integrable_sq
  rw [← h3]
  refine integral_mono h2 hΓ fun k => ?_
  have hbk := MeanDeriv.isBase_ofReal hM (show M.s₀ < ρ by linarith) k
  have h4 := (slowPartForm M hM _ k hbk κ' hκ' v).2.2.2.2.1
  have h5 : 0 ≤ κ'⁻¹ * M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' v) (M.slowGrad (.ofReal ρ) k κ' v) :=
    mul_nonneg (inv_pos.2 hκ').le (integral_nonneg fun η => (mobility_posDef hM hbk).posSemidef.dotProduct_mulVec_nonneg _)
  have h6 : ∫ η, Y (k, η) ^ 2 ∂ν k = ∫ η, M.fast (.ofReal ρ) k κ' v η ^ 2 ∂M.etaLaw (.ofReal ρ) k := by
    rw [hν]
    refine integral_congr_ae ?_
    filter_upwards [eY k] with η h7
    rw [h7]
  simp only
  rw [h6, h4]
  exact le_add_of_nonneg_right h5

end TwoScale

open TwoScale ObsForm ObsResponse

/-- **Corollary 16.5, Freezing the observation** (`Phi44Eps.FreezeObservation.Stmt`, line 6361). -/
theorem freezeObservation : Phi44Eps.FreezeObservation.Stmt := by
  intro M hM R h hR ρ hρ hρR κ hκ v
  have hb := hR.base
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hρ' : M.s₀ < ρ := by linarith
  obtain ⟨hP, ν, hνM, hν, hmix⟩ := exists_kernel hM hb hρ hρR
  obtain ⟨hΓ, hle⟩ := (obsOrderFreezing M hM R h hR ρ hρ hρR.le).1 κ hκ v
  refine ⟨hΓ, sub_nonneg.2 hle, ?_⟩
  obtain ⟨-, -, -, henergy, -, -, hid, hmob⟩ := twoScaleIdentity M hM R h hR ρ hρ hρR κ κ hκ hκ v (fun _ => v) ⟨measurable_const, integrable_const _⟩
  have hnoise := abs_noiseTerm_le hM hb hρ hρR hκ hκ v v hΓ
  have hS := slowPartForm M hM R h hb κ hκ v
  -- the left side of the identity
  have hflux : M.towerMean ρ R h (fun _ η => v ⬝ᵥ M.flux R h κ v η) = κ * M.response R h κ v v := by
    have h1 : Integrable (fun η => v ⬝ᵥ M.flux R h κ v η) (M.etaLaw R h) := (gradientUnique M hM R h hb _ _ _ _ (centred_hasGradient hM hb v) hS.1).2.2.1
    rw [hmix] at h1
    have h2 := integral_mean h1
    simp only [hν, ← hmix] at h2
    exact h2.trans ((hS.2.2.2.1 v).2).symm
  set G := M.response R h κ v v with hG
  set G' := ∫ k, M.response (.ofReal ρ) k κ v v ∂M.obsLaw ρ R h with hG'
  have hG0' : 0 ≤ G' := integral_nonneg fun k => response_nonneg hM (MeanDeriv.isBase_ofReal hM hρ' k) hκ v
  have hG0 : 0 ≤ G := hG0'.trans hle
  have hκG : 0 ≤ κ * G := mul_nonneg hκ.le hG0
  have hE : M.energy R h (M.slowGrad R h κ v) (M.slowGrad R h κ v) ≤ κ * G := hS.2.2.2.2.2.2.2.2
  have hE' : ∫ k, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ v) (M.slowGrad (.ofReal ρ) k κ v) ∂M.obsLaw ρ R h ≤ κ * G := by
    refine (integral_mono henergy (hΓ.const_mul κ) fun k => (slowPartForm M hM _ k (MeanDeriv.isBase_ofReal hM hρ' k) κ hκ v).2.2.2.2.2.2.2.2).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle hκ.le
  have hq : 0 ≤ (M.s₀ / ρ) ^ M.α := Real.rpow_nonneg (div_pos h0 hρ0).le _
  have hd : 0 ≤ 2 * M.d ρ := by
    have := θ_pos hM
    rw [Mobility.d_eq h0 hρ0]
    positivity
  have b1 : |M.mobTerm ρ R h κ κ (fun _ => v) v| ≤ κ * (2 * (M.s₀ / ρ) ^ M.α * G) := by
    refine hmob.trans ?_
    calc _ ≤ 2 * (M.s₀ / ρ) ^ M.α * √(κ * G) * √(κ * G) := by gcongr
      _ = _ := by
        rw [mul_assoc, Real.mul_self_sqrt hκG]
        ring
  have b2 : |M.noiseTerm ρ R h κ (fun _ => v) (M.slowGrad R h κ v)| ≤ κ * (√(2 * M.d ρ / κ) * G) := by
    refine hnoise.trans ?_
    calc _ ≤ √G * √(2 * M.d ρ * (κ * G)) := by gcongr
      _ = _ := by
        have e : 2 * M.d ρ * (κ * G) = κ ^ 2 * (2 * M.d ρ / κ) * G := by field_simp
        rw [e, Real.sqrt_mul (mul_nonneg (sq_nonneg κ) (div_nonneg hd hκ.le)), Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le]
        calc _ = κ * √(2 * M.d ρ / κ) * (√G * √G) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hG0, mul_assoc]
  rw [div_self hκ.ne', sub_self, zero_mul, add_zero] at hid
  have hid' : κ * G = κ * G' + M.mobTerm ρ R h κ κ (fun _ => v) v - M.noiseTerm ρ R h κ (fun _ => v) (M.slowGrad R h κ v) := hflux.symm.trans hid
  refine le_of_mul_le_mul_left ?_ hκ
  linarith only [hid', (le_abs_self _).trans b1, (neg_abs_le _).trans' (neg_le_neg b2)]

end Phi44Eps.Proofs
