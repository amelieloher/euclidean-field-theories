module

public import Phi44Eps.Proofs.S1112.Coupling.Consist
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# The constants of the coupling

Paper `paper/phi44eps.tex`, lines 3944–3962. The hypotheses on the two equations hold for all small `ε` and all lengths `R ≥ R_g` (`exists_params`). The constant `C_a` of Proposition 10.2 is read at one absolute value
of `(c₁, R_*)`; since `𝓔_R` increases with `c₁` and `R_*` and decreases with `R` (`lateError_le`), it serves for all larger values of `c₁` and `R_*` and for all lengths `u ≥ R` with the error `𝓔_R`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

variable {ε : ℝ} {g : ℝ≥0∞}

/-- The factor `R_g / R_*`. -/
private noncomputable def fac (ε : ℝ) (g : ℝ≥0∞) : ℝ := Real.exp (3 / ε * (Real.log (1 / ε) + Real.posLog (ε / (min g 1).toReal)))

private theorem lateLength_eq (Rstar ε : ℝ) (g : ℝ≥0∞) : lateLength Rstar ε g = Rstar * fac ε g := rfl

private theorem fac_ge (h0 : 0 < ε) (h1 : ε ≤ 1) : (ε ^ 2)⁻¹ ≤ fac ε g := by
  have a1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div h0]; exact h1)
  have a2 : 0 ≤ Real.posLog (ε / (min g 1).toReal) := Real.posLog_nonneg
  have a3 : 2 ≤ 3 / ε := by rw [le_div_iff₀ h0]; linarith
  have a4 : (ε ^ 2)⁻¹ = Real.exp (2 * Real.log (1 / ε)) := by
    rw [two_mul, Real.exp_add, Real.exp_log (by positivity), one_div, sq, mul_inv]
  rw [a4, fac]
  exact Real.exp_le_exp.2 (by nlinarith)

theorem le_lateLength {Rstar : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hR : 0 < Rstar) : Rstar ≤ lateLength Rstar ε g := by
  have a1 : 1 ≤ fac ε g := le_trans (by rw [one_le_inv₀ (by positivity)]; exact pow_le_one₀ h0.le h1) (fac_ge h0 h1)
  rw [lateLength_eq]
  exact le_mul_of_one_le_right hR.le a1

theorem lateLength_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) : lateLength R₁ ε g ≤ lateLength R₂ ε g :=
  mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The error decreases with the length and increases with `c₁` and `R_*`. -/
theorem lateError_le {c c₁ R₁ R₂ R u : ℝ} (h0 : 0 < R₁) (h1 : R₁ ≤ R₂) (hc : c ≤ c₁) (hw : 0 < rateExp c₁ ε) (hR : lateLength R₂ ε g ≤ R) (hu : R ≤ u) :
    lateError c R₁ ε g u ≤ lateError c₁ R₂ ε g R := by
  have a1 : 0 < lateLength R₁ ε g := mul_pos h0 (Real.exp_pos _)
  have a2 : lateLength R₁ ε g ≤ lateLength R₂ ε g := lateLength_mono h1
  have a3 : 0 < lateLength R₂ ε g := a1.trans_le a2
  have a4 : 1 ≤ R / lateLength R₂ ε g := (one_le_div a3).2 hR
  have a5 : R / lateLength R₂ ε g ≤ u / lateLength R₁ ε g := div_le_div₀ (a3.le.trans (hR.trans hu)) hu a1 a2
  have a6 : rateExp c₁ ε ≤ rateExp c ε := by unfold rateExp; nlinarith [sq_nonneg ε]
  unfold lateError
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
  exact (Real.rpow_le_rpow_of_nonpos (one_pos.trans_le a4) a5 (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le a4 (by linarith))

/-- `R⁻¹ ≤ 𝓔_R`. -/
theorem inv_le_lateError {c₁ Rstar R : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hRs : 1 ≤ Rstar) (hc : 0 ≤ c₁) (hR : lateLength Rstar ε g ≤ R) : R⁻¹ ≤ lateError c₁ Rstar ε g R := by
  have a1 : (ε ^ 2)⁻¹ ≤ lateLength Rstar ε g := (fac_ge h0 h1).trans (le_mul_of_one_le_left (Real.exp_pos _).le hRs)
  have a2 : 0 < lateLength Rstar ε g := (inv_pos.2 (by positivity)).trans_le a1
  have a3 : 1 ≤ R / lateLength Rstar ε g := (one_le_div a2).2 hR
  have a4 : -1 ≤ -rateExp c₁ ε := by unfold rateExp; nlinarith [sq_nonneg ε, mul_nonneg hc (sq_nonneg ε)]
  have a5 := Real.rpow_le_rpow_of_exponent_le a3 a4
  rw [Real.rpow_neg_one, inv_div] at a5
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a5 (sq_nonneg ε))
  rw [← mul_div_assoc, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (a2.le.trans hR)
  calc (1 : ℝ) = ε ^ 2 * (ε ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left a1 (sq_nonneg ε)

/-- The running mass at the critical point. -/
theorem exists_running : ∃ Rs ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
    IsFerroParam g (-criticalMass ε g) ∧ ∀ u, Rs ≤ u → runningMass ε g (criticalMass ε g) u ≤ 11 / 10 := by
  obtain ⟨Cw, C, h⟩ := criticalMassFlowCritical.exists
  obtain ⟨K, -, ⟨ε₀, hε₀, h1⟩, hδ, -⟩ := (h.and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).exists
  refine ⟨K.Rstar, ε₀, hε₀, fun ε h0 hlt g hg => ?_⟩
  obtain ⟨-, h2, h3, -⟩ := h1 ε h0.le hlt g hg
  refine ⟨h2, fun u hu => ?_⟩
  have h4 := (abs_le.1 (h3 u hu).mass).2
  linarith [hδ.2]

/-- **The hypotheses on the two equations.** -/
theorem exists_params (h1 : FixedPointRate.Stmt) (h2 : FixedPointLimits.partLipschitz.Stmt) :
    ∃ Ca c₀ R₀ : ℝ, 0 ≤ Ca ∧ 0 < c₀ ∧ 1 ≤ R₀ ∧ ∀ c₁, c₀ ≤ c₁ → ∀ Rstar, R₀ ≤ Rstar → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      StarHyp ε ∧ ∀ g : ℝ≥0∞, 0 < g → ∀ R, lateLength Rstar ε g ≤ R →
        LatHyp ε g (criticalMass ε g) R ∧ R⁻¹ ≤ lateError c₁ Rstar ε g R ∧ ∀ u, R ≤ u → RateAt ε g u Ca (lateError c₁ Rstar ε g R) := by
  obtain ⟨Rs, ε₁, hε₁, r1⟩ := exists_running
  obtain ⟨R₁, -, h1⟩ := h1
  obtain ⟨c₀, hc₀, h1⟩ := h1 (max (max R₁ Rs) 1) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨ε₂, C, Ca, hε₂, h1⟩ := h1 c₀ le_rfl
  obtain ⟨ε₃, hε₃, h2⟩ := h2
  refine ⟨max (Ca 1) 0, c₀, max (max R₁ Rs) 1, le_max_right _ _, hc₀, le_max_right _ _, fun c₁ hc Rstar hRs => ?_⟩
  have hc1 : 0 < c₁ := hc₀.trans_le hc
  refine ⟨min (min (min ε₁ ε₂) ε₃) (min (1 / 10) c₁⁻¹), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4, e5⟩ : ((ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃) ∧ ε < 1 / 10 ∧ ε < c₁⁻¹ := by simpa only [lt_min_iff] using hlt
  have hR1 : 1 ≤ Rstar := (le_max_right _ _).trans hRs
  have hε1 : ε ≤ 1 := by linarith
  have hw : 0 < rateExp c₁ ε := by
    have a1 : c₁ * ε < 1 := by
      have a2 := mul_lt_mul_of_pos_left e5 hc1
      rwa [mul_inv_cancel₀ hc1.ne'] at a2
    unfold rateExp
    nlinarith
  refine ⟨⟨⟨h0.le, e4.le⟩, (r1 ε h0 e1 1 one_pos).1, ?_, fun f q hf hg hq => ((h2 ε h0 e3).1 f hf hg 1 one_pos).2 q hq⟩, fun g hg R hR => ⟨⟨⟨h0.le, e4.le⟩, (r1 ε h0 e1 g hg).1, le_rfl, ?_, fun u hu => ?_⟩, ?_, ?_⟩⟩
  · exact (tendsto_natCast_atTop_atTop.eventually_ge_atTop Rs).mono fun N hN => (r1 ε h0 e1 1 one_pos).2 _ hN
  · exact hR1.trans ((le_lateLength h0 hε1 (by linarith)).trans hR)
  · exact (r1 ε h0 e1 g hg).2 u (((le_max_right _ _).trans (le_max_left _ _)).trans (hRs.trans ((le_lateLength h0 hε1 (by linarith)).trans (hR.trans hu))))
  · exact inv_le_lateError h0 hε1 hR1 hc1.le hR
  · intro u hu h hh p q hq
    have b1 := (((h1 ε h0 e2).2 g hg).2 u ((lateLength_mono hRs).trans (hR.trans hu))).2 h hh
    have b2 := b1.2 1 p q q le_rfl hq hq
    have b3 := lateError_le (one_pos.trans_le (le_max_right (max R₁ Rs) 1)) hRs hc hw hR hu
    have b4 : 0 ≤ lateError c₀ (max (max R₁ Rs) 1) ε g u :=
      mul_nonneg (sq_nonneg ε) (Real.rpow_nonneg (div_nonneg (by linarith [(le_lateLength (g := g) h0 hε1 (one_pos.trans_le hR1))]) (mul_nonneg (by positivity) (Real.exp_pos _).le)) _)
    have b5 : 0 ≤ (1 + c2Amplitude h p) ^ 80 := Even.pow_nonneg (by decide) _
    refine ((le_add_of_nonneg_right (abs_nonneg _)).trans b2).trans (mul_le_mul_of_nonneg_right ?_ b5)
    exact mul_le_mul (le_max_left _ _) b3 b4 (le_max_right _ _)

end Phi44Eps.Proofs.ObsCoupling
