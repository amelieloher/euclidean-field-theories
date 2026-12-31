module

public import Phi44Eps.Statements.S17.GoodRates
public import Phi44Eps.Statements.S17.LowerJunction
import Mathlib.Analysis.Complex.ExponentialBounds
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S17.Good.Chain
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S17.Good.Mean
import Phi44Eps.Proofs.S17.Good.Rates
import Phi44Eps.Proofs.S17.Good.SatInputs
import Phi44Eps.Proofs.S17.Good.Step

/-!
# Proposition 17.5, Saturation

Paper `paper/phi44eps.tex`, `p.junc.sat`, lines 7130–7168. The target is `responseSaturation_of`. The lower bound and the integrability are the freezing inequality (Lemma 16.3(iii)). For the upper bound one step (`step_le`) is iterated
along `ρ/ℓ ↦ (ρ/ℓ)^{14}` up to `ρ = T`, where the mean is `ℓ^α` (`chain_le`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace GoodRate

variable {T κ ρ : ℝ} {M : ObsModel}

/-- The mean response at `T` is `ℓ^α`. -/
private theorem satMean_self (hM : M.IsAdmissible) (hT : 4 * M.s₀ ≤ T) (hκ : 0 < κ) : satMean M T κ T = M.length (.ofReal T) κ ^ M.α := by
  have e : M.obsLaw T (.ofReal T) 0 = Measure.dirac 0 := ObsLaws.obsLaw_self hM.param.1 (by linarith [hM.s₀_pos]) 0
  rw [satMean, e, integral_dirac, ObsSlopes.length_rpow hM (FastPart.isLongBase hM hT 0).base hκ]
  rfl

/-- The freezing inequality for the zero wave. -/
private theorem satMean_mem (hM : M.IsAdmissible) (hρ : 4 * M.s₀ ≤ ρ) (hρT : ρ ≤ T) (hκ : 0 < κ) :
    Integrable (fun k => M.response (.ofReal ρ) k κ (zeroWave M.N) (zeroWave M.N)) (M.obsLaw ρ (.ofReal T) 0) ∧ 0 ≤ satMean M T κ ρ ∧ satMean M T κ ρ ≤ M.length (.ofReal T) κ ^ M.α := by
  have hB := FastPart.isLongBase hM (hρ.trans hρT) 0
  obtain ⟨h1, h2⟩ := (obsOrderFreezing M hM _ 0 hB ρ hρ (ENNReal.ofReal_le_ofReal hρT)).1 κ hκ (zeroWave M.N)
  refine ⟨h1, integral_nonneg fun k => ObsForm.response_nonneg hM (FastPart.isLongBase hM hρ k).base hκ _, h2.trans_eq ?_⟩
  rw [ObsSlopes.length_rpow hM hB.base hκ]
  rfl

end GoodRate

open GoodRate

/-- **Proposition 17.5, Saturation** (`Phi44Eps.ResponseSaturation.Stmt`, line 7130), from the lower junction. The exponent is `15`. -/
theorem responseSaturation_of (h : Phi44Eps.LowerJunction.Stmt) : Phi44Eps.ResponseSaturation.Stmt := by
  intro K
  obtain ⟨c₁, C₁, C₂, C₃, C₄, hc, hc1, hC₁, hC₂, hC₃, hC₄, HI⟩ := exists_satInputs h K
  set E : ℝ := 23521 ^ 9 * (C₁ * √(2 * C₂ * ((1 + 4 * C₄) * (Real.exp 1 * (512 * 6 ^ 3)))) * (1 + 1 / c₁) ^ 2 + C₃ * (512 * (6 / c₁) ^ 3)) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨15, ((basics K (max 3 (2 * E))).and HI).mono ?_⟩
  rintro J M Rmax ⟨B, I⟩ T κ hT hG ℓ ρ ⟨hℓρ, hρ⟩ Γ
  have hM := B.adm
  have h0 := hM.s₀_pos
  have F := good_facts B hG
  have hκ := F.rate_pos
  obtain ⟨hℓ0, -, -⟩ := invMob_mul hM F.le_T hκ
  change 0 < ℓ at hℓ0
  have hℓ4 : 4 * M.s₀ ≤ ℓ := F.le_length
  have hℓT : ℓ ≤ T := F.length_le_T
  have hα := (alpha_mem hM).1
  have hα2 := (alpha_mem hM).2
  have hΛ3 : 3 ≤ J.Λ := (le_max_left _ _).trans B.A_le
  have hΛE : 2 * E ≤ J.Λ := (le_max_right _ _).trans B.A_le
  have hΛ0 : 0 < J.Λ := by linarith
  have hℓα : 0 < ℓ ^ M.α := Real.rpow_pos_of_pos hℓ0 _
  have hρ0 : 0 < ρ := hℓ0.trans_le hℓρ
  have hτ : 1 ≤ T / ℓ := (one_le_div hℓ0).2 hℓT
  have ht : 1 ≤ ρ / ℓ := (one_le_div hℓ0).2 hℓρ
  have ht14 : (ρ / ℓ) ^ 14 ≤ T / ℓ := by
    have h1 : ρ / ℓ ≤ (T / ℓ) ^ (1 / 14 : ℝ) := (div_le_iff₀' hℓ0).2 hρ
    calc (ρ / ℓ) ^ 14 ≤ ((T / ℓ) ^ (1 / 14 : ℝ)) ^ 14 := pow_le_pow_left₀ (by linarith) h1 14
      _ = T / ℓ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
  have hρT : ρ ≤ T := (div_le_div_iff_of_pos_right hℓ0).1 ((le_self_pow₀ ht (by norm_num)).trans ht14)
  obtain ⟨g1, g2, g3⟩ := satMean_mem hM (hℓ4.trans hℓρ) hρT hκ
  refine ⟨g1, sub_nonneg.2 g3, ?_⟩
  change ℓ ^ M.α - satMean M T κ ρ ≤ _
  have e2 : (ℓ / ρ) ^ (M.α / 20) = (ρ / ℓ) ^ (-(M.α / 20)) := by rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have e15 : J.Λ ^ (15 : ℝ) = J.Λ ^ 14 * J.Λ := by
    rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hΛ14 : 1 ≤ J.Λ ^ 14 := one_le_pow₀ (by linarith)
  rw [e2, e15]
  have hP : 0 < (ρ / ℓ) ^ (-(M.α / 20)) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_total (Real.exp 1) (ρ / ℓ) with hte | hte
  · -- the induction
    have hend : ℓ ^ M.α - satMean M T κ (ℓ * (T / ℓ)) ≤ 0 := by
      rw [mul_div_cancel₀ _ hℓ0.ne', satMean_self hM F.le_T hκ]
      exact (sub_self _).le
    have hmain := chain_le (U := fun t => ℓ ^ M.α - satMean M T κ (ℓ * t)) (p := M.α / 20) (A := E * J.Λ ^ 14 * ℓ ^ M.α) (τ := T / ℓ) (by linarith) (by positivity) hend (fun t θ h1 h2 h3 h4 => by
      have ht1 : 1 < t := (Real.one_lt_exp_iff.2 one_pos).trans_le h1
      have hθ : t < θ := (lt_self_pow₀ ht1 (by norm_num)).trans_le h2
      have hs := step_le I B F hT hG (ρ := ℓ * t) (R := ℓ * θ) (le_mul_of_one_le_right hℓ0.le ht1.le) (mul_lt_mul_of_pos_left hθ hℓ0) ((le_div_iff₀' hℓ0).1 h4) hc hc1 hC₁ hC₂ hC₃ hC₄
        (by rwa [mul_div_cancel_left₀ _ hℓ0.ne', mul_div_cancel_left₀ _ hℓ0.ne']) (by rwa [mul_div_cancel_left₀ _ hℓ0.ne', mul_div_cancel_left₀ _ hℓ0.ne'])
      rw [mul_div_cancel_left₀ _ hℓ0.ne', ← hE] at hs
      change satMean M T κ (ℓ * θ) ≤ satMean M T κ (ℓ * t) + E * J.Λ ^ 14 * t ^ (-(M.α / 20)) * ℓ ^ M.α at hs
      linarith) hte ht14
    beta_reduce at hmain
    rw [mul_div_cancel₀ _ hℓ0.ne'] at hmain
    refine hmain.trans ?_
    have h5 := mul_le_mul_of_nonneg_left hΛE (by positivity : 0 ≤ J.Λ ^ 14 * (ρ / ℓ) ^ (-(M.α / 20)) * ℓ ^ M.α)
    linarith
  · -- short lengths
    have h1 : 1 / 3 ≤ (ρ / ℓ) ^ (-(M.α / 20)) := by
      calc (1 / 3 : ℝ) ≤ Real.exp (-1) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
        _ ≤ Real.exp (-(M.α / 20)) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 1 ^ (-(M.α / 20)) := (Real.exp_one_rpow _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) hte (by linarith)
    have h2 : 1 ≤ J.Λ ^ 14 * J.Λ * (ρ / ℓ) ^ (-(M.α / 20)) := by
      have h3 : 3 ≤ J.Λ ^ 14 * J.Λ := by nlinarith
      nlinarith
    have h4 := le_mul_of_one_le_left hℓα.le h2
    linarith

end Phi44Eps.Proofs
