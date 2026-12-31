module

public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S18A.Block.CutBlock
import Phi44Eps.Proofs.S18A.Block.Cutoff
import Phi44Eps.Proofs.S18A.Block.Facts
import Phi44Eps.Proofs.S18A.Block.Means
import Phi44Eps.Proofs.S18A.Block.Rates
import Phi44Eps.Proofs.S18A.Block.SlowEnergy
import Phi44Eps.Proofs.S18A.Diffusion.Main
import Phi44Eps.Proofs.S18A.Diffusion.Prediction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The upper bound of the rate of a block

Paper `paper/phi44eps.tex`, lines 7638–7672 (Step 2 of the proof of Proposition 18.1): if `S_{r,K}(ω) ≤ 1/8` and `K` is large, then `ω ≤ C(1+K) e^{-αK} N_r/N_R`. The test function is `ψu` with `u = E_{r,·}[U_v]`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

/-- The logarithm of the size at the sites `|x| ≤ C₂(1+K)R` (line 7655). -/
private theorem log_scalar {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) : Real.log (Real.exp 1 + b * (1 + K) * Real.exp K) ≤ (b + 5) * (1 + K) := by
  have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have h3 : 1 ≤ Real.exp K := Real.one_le_exp hK
  have h4 : 3 + b ≤ Real.exp (3 + b) := by linarith [Real.add_one_le_exp (3 + b)]
  have h5 : Real.exp 1 + b * (1 + K) * Real.exp K ≤ Real.exp (3 + b + K + K) := by
    rw [Real.exp_add, Real.exp_add]
    have h6 : 1 ≤ Real.exp K * Real.exp K := by nlinarith
    calc _ ≤ 3 * (Real.exp K * Real.exp K) + b * (Real.exp K * Real.exp K) := by
          refine add_le_add (h1.trans (by linarith)) ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by linarith)) hb
      _ = (3 + b) * (Real.exp K * Real.exp K) := by ring
      _ ≤ Real.exp (3 + b) * (Real.exp K * Real.exp K) := mul_le_mul_of_nonneg_right h4 (by linarith)
      _ = _ := by ring
  refine (Real.log_le_log (by positivity) h5).trans ?_
  rw [Real.log_exp]
  nlinarith [mul_nonneg hb hK]

/-- `e^{-aK} ≤ b⁻¹` if `K ≥ b > 0` and `a ≥ 1`. -/
theorem exp_neg_le_inv {a b K : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (hK : b ≤ K) : Real.exp (-(a * K)) ≤ b⁻¹ := by
  rw [Real.exp_neg]
  refine inv_anti₀ hb ?_
  have h1 := Real.add_one_le_exp (a * K)
  nlinarith

/-- The constants of the energy of `ψu` (lines 7655–7668). -/
private theorem energy_scalar {D₁ A C C₄ K X V S l N ρ E y₇ y₄ : ℝ} (hD₁ : 0 ≤ D₁) (hA : 0 ≤ A) (hK : 0 ≤ K) (hC₄ : 0 ≤ C₄) (hX : 0 ≤ X) (hV : 0 ≤ V) (h0 : 0 ≤ N * ρ * E)
    (h1 : S * l ≤ C₄ * (1 + K)) (h2 : N * ρ * E ≤ 32 * C ^ 6 * V * X) (h3 : y₇ ≤ A * X) (h4 : y₄ ≤ A * X) :
    2 * (D₁ * (S * l * N * ρ * E + y₇ * V)) + 2 * A ^ 3 * y₄ * (A ^ 4 * V) ≤ (64 * D₁ * C₄ * C ^ 6 + 2 * D₁ * A + 2 * A ^ 8) * (1 + K) * X * V := by
  have a1 : S * l * N * ρ * E ≤ C₄ * (1 + K) * (32 * C ^ 6 * V * X) := by
    calc _ = S * l * (N * ρ * E) := by ring
      _ ≤ C₄ * (1 + K) * (N * ρ * E) := mul_le_mul_of_nonneg_right h1 h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have a2 : 2 * A ^ 3 * y₄ * (A ^ 4 * V) ≤ 2 * A ^ 8 * X * V := by
    calc _ = 2 * A ^ 7 * V * y₄ := by ring
      _ ≤ 2 * A ^ 7 * V * (A * X) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have a3 := mul_le_mul_of_nonneg_left (add_le_add a1 (mul_le_mul_of_nonneg_right h3 hV)) hD₁
  have a4 : 0 ≤ (2 * D₁ * A + 2 * A ^ 8) * X * V * K := by positivity
  linarith

variable {c₁ A Rmax r R κ : ℝ} {M : ObsModel}

/-- **The moments of `u = E_{r,·}[U_v]`** (e.exist.u, line 7648). -/
private theorem slow_mean (I : ObsInputs c₁ A M Rmax) (hr : 4 * M.s₀ ≤ r) (hrR : r < R) (hR : A * R ≤ Rmax) (hδ : 2 * A ^ 6 * (r / R) ^ M.α ≤ (1 / 400 : ℝ) ^ 2) (hκ : 0 < κ)
    (hΓ : M.response (.ofReal R) 0 κ (farWave M.N R) (farWave M.N R) ≤ farVar M R / 32) {u : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)}
    (h2 : ∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, u k = ∫ η, M.slow (.ofReal R) 0 κ (farWave M.N R) η ∂M.etaLaw (.ofReal r) k) :
    ∫ k, u k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ 101 / 100 * farVar M R ∧ Integrable (fun k => u k ^ 4) (blockObsLaw M.N M.ε M.g M.lam r R) ∧
    ∫ k, u k ^ 4 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ (A ^ 4 * farVar M R) ^ 2 ∧ 94 / 100 * farVar M R ≤ ∫ k, farPrediction M.N M.ε M.g M.lam r R k * u k ∂blockObsLaw M.N M.ε M.g M.lam r R := by
  have hM := I.adm
  have hs := hM.s₀_pos
  have hb0' := MeanDeriv.isBase_ofReal hM (show M.s₀ < R by linarith) (0 : M.Fld)
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) 0
  obtain ⟨hV, -⟩ := I.wave_size (hr.trans hrR.le) hR
  obtain ⟨hU4, i4, m4⟩ := I.four_slow (hr.trans hrR.le) hR hκ
  obtain ⟨s1, s2⟩ := CostDual.slow_identities hM hb0' hκ (farWave M.N R)
  have hEn := (slowPartForm M hM (.ofReal R) 0 hb0' κ hκ (farWave M.N R)).2.2.2.2.2.2.2.2
  have hE0 : 0 ≤ M.energy (.ofReal R) 0 (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) := CostDual.energy_nonneg hM hb0' _
  have hΓ0 : 0 ≤ M.response (.ofReal R) 0 κ (farWave M.N R) (farWave M.N R) := nonneg_of_mul_nonneg_right (hE0.trans hEn) hκ
  have hE1 := mul_nonneg (inv_nonneg.2 hκ.le) hE0
  rw [← CostDual.integral_centred_sq hM hb0'] at s2
  obtain ⟨b1, b2, -, -⟩ := second_moments I hr hrR hR (by norm_num) hδ (by norm_num)
  have hUm : Measurable (M.slow (.ofReal R) 0 κ (farWave M.N R)) := (Lp.stronglyMeasurable (M.slowPair (.ofReal R) 0 κ (farWave M.N R)).fst).measurable
  have hU2 : MemLp (M.slow (.ofReal R) 0 κ (farWave M.N R)) 2 (M.etaLaw (.ofReal R) 0) := hU4.mono_exponent (by norm_num)
  have b3 := abs_pairing_sub_le I hr hrR hR (by norm_num) hδ hUm hU2
  obtain ⟨-, b5, b6⟩ := condMean_moments hM (show M.s₀ < r by linarith) hrR hU2
  obtain ⟨b7, b8⟩ := b6 i4
  generalize M.slow (.ofReal R) 0 κ (farWave M.N R) = U at *
  generalize farVar M R = V at *
  have hUU : ∫ η, U η ^ 2 ∂M.etaLaw (.ofReal R) 0 ≤ 101 / 100 * V := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq (integral_congr_ae ?_)) (b5.trans hUU)
    filter_upwards [h2] with k hk
    rw [hk]
  · refine b7.congr ?_
    filter_upwards [h2] with k hk
    rw [hk]
  · refine le_trans (le_of_eq (integral_congr_ae ?_)) (b8.trans (m4.trans_eq (by ring)))
    filter_upwards [h2] with k hk
    rw [hk]
  · have a1 : ∫ k, farPrediction M.N M.ε M.g M.lam r R k * u k ∂blockObsLaw M.N M.ε M.g M.lam r R = ∫ k, farPrediction M.N M.ε M.g M.lam r R k * (∫ η, U η ∂M.etaLaw (.ofReal r) k) ∂blockObsLaw M.N M.ε M.g M.lam r R := by
      refine integral_congr_ae ?_
      filter_upwards [h2] with k hk
      rw [hk]
    have a2 : √V * √(∫ η, U η ^ 2 ∂M.etaLaw (.ofReal R) 0) ≤ 2 * V := by
      rw [← Real.sqrt_mul hV.le, Real.sqrt_le_left (by positivity)]
      nlinarith
    rw [a1]
    linarith [(abs_le.1 b3).1]

/-- **The comparison of rates** (line 7671): a good test function at the rate `ω₁` shows `S_{r,K}(ω₁) > 1/8`. -/
private theorem rate_lt (hM : M.IsAdmissible) (hr0 : 0 < r) {K ω ω₁ V : ℝ} (hK0 : 0 < K) (hRe : R = r * Real.exp K) (hω : 0 < ω) (hω₁ : 0 < ω₁) (hV : 0 < V) (hS : staticCorr M.N M.ε M.g M.lam r K ω ≤ 1 / 8)
    {u : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)} {W : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)} (h : InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u W)
    (h1 : ∫ k, farPrediction M.N M.ε M.g M.lam r R k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ V) (h2 : ∫ k, u k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ 101 / 100 * V)
    (h3 : 8 / 10 * V ≤ ∫ k, farPrediction M.N M.ε M.g M.lam r R k * u k ∂blockObsLaw M.N M.ε M.g M.lam r R)
    (h4 : ∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r R *ᵥ (W k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ ω₁ * V) : ω < ω₁ := by
  subst hRe
  have hrR : r < r * Real.exp K := lt_mul_of_one_lt_right hr0 (Real.one_lt_exp_iff.2 hK0)
  have k2 := (blockDiffusionFactsResolvent M.N M.ε M.g M.lam r K ω₁ ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hK0 hω₁).1 u W h
  have k3 := (blockDiffusionFactsSpectral M.N M.ε M.g M.lam r K ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hK0).2.2.1
  have hD := (BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR).1.posSemidef
  have k7 : 0 ≤ ∫ k, farPrediction M.N M.ε M.g M.lam r (r * Real.exp K) k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) := integral_nonneg fun _ => sq_nonneg _
  have k8 : 0 ≤ ∫ k, u k ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) := integral_nonneg fun _ => sq_nonneg _
  have k9 : 0 ≤ ∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r (r * Real.exp K) *ᵥ (W k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) :=
    integral_nonneg fun k => by simpa using hD.dotProduct_mulVec_nonneg (W k).ofLp
  dsimp only at k2
  by_contra hcon
  have k6 : staticCorr M.N M.ε M.g M.lam r K ω₁ ≤ 1 / 8 := (k3.monotoneOn hω₁ hω (not_lt.1 hcon)).trans hS
  have k5 : ω₁⁻¹ * ∫ k, (W k).ofLp ⬝ᵥ (blockWindow M.N M.ε r (r * Real.exp K) *ᵥ (W k).ofLp) ∂blockObsLaw M.N M.ε M.g M.lam r (r * Real.exp K) ≤ V := by
    rw [inv_mul_le_iff₀ hω₁]
    exact h4
  have k10 : (8 / 10 * V) ^ 2 ≤ 1 / 8 * V * (101 / 100 * V + V) := by
    refine (pow_le_pow_left₀ (by positivity) h3 2).trans (k2.trans ?_)
    exact mul_le_mul (mul_le_mul k6 h1 k7 (by norm_num)) (add_le_add h2 k5) (add_nonneg k8 (mul_nonneg (inv_nonneg.2 hω₁.le) k9)) (by positivity)
  nlinarith [mul_pos hV hV]

/-- The powers of `R/r` in e.exist.crude: `e^{-4K} ≤ A e^{-αK} N_r/N_R`. -/
theorem exp_le_ratio {A K α N N' : ℝ} (hα : α ≤ 8 / 5) (hK : 0 ≤ K) (hN' : 0 < N') (h : N' ≤ A * Real.exp K * N) : Real.exp (-(4 * K)) ≤ A * (Real.exp (-(α * K)) * (N / N')) := by
  have a1 : Real.exp (-K) ≤ A * (N / N') := by
    rw [Real.exp_neg, ← mul_div_assoc, le_div_iff₀ hN', inv_mul_le_iff₀ (Real.exp_pos K)]
    linarith
  calc Real.exp (-(4 * K)) ≤ Real.exp (-(α * K)) * Real.exp (-K) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith
    _ ≤ Real.exp (-(α * K)) * (A * (N / N')) := mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le
    _ = _ := by ring

private theorem size_scalar {A b K : ℝ} (hA : 1 ≤ A) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    √(Real.log (Real.exp 1 + b * (1 + K) * Real.exp K)) * √(32 * A * (1 + K)) ≤ 32 * A * (b + 5) * (1 + K) := by
  have h1 : 1 ≤ 32 * A * (b + 5) := by nlinarith
  generalize hC : 32 * A * (b + 5) = C at *
  calc _ ≤ √((b + 5) * (1 + K)) * √(32 * A * (1 + K)) := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (log_scalar hb hK)) (Real.sqrt_nonneg _)
    _ = √(C * (1 + K) ^ 2) := by
        rw [← Real.sqrt_mul (by positivity), ← hC]
        congr 1
        ring
    _ ≤ C * (1 + K) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (mul_nonneg (by linarith : 0 ≤ C) (sq_nonneg (1 + K)))]

private theorem cost_scalar {α C K E N N' ρ ρ' V : ℝ} (hρ : ρ = Real.exp (-(α * K)) * ρ') (hN : 0 < N) (hN' : 0 < N') (h : E * (ρ' * N') ≤ 32 * C ^ 6 * V) :
    N * ρ * E ≤ 32 * C ^ 6 * V * (Real.exp (-(α * K)) * (N / N')) := by
  calc _ = E * (ρ' * N') * (Real.exp (-(α * K)) * (N / N')) := by
        rw [hρ]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

private theorem tail_scalar {A K V : ℝ} (hA : 1 ≤ A) (hV : 0 ≤ V) (hK : 320000 * A ^ 6 ≤ K) : A * Real.exp (-(4 * (1 + K))) * (A ^ 4 * V) ≤ 1 / 10 * V := by
  have hA0 : 0 < A := by linarith
  have h5 : A ^ 5 ≤ A ^ 6 := pow_le_pow_right₀ hA (by norm_num)
  have a2 : Real.exp (-(4 * (1 + K))) ≤ (320000 * A ^ 6)⁻¹ :=
    (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_inv (show (1 : ℝ) ≤ 4 by norm_num) (show 0 < 320000 * A ^ 6 by positivity) hK)
  have a3 : A ^ 5 * (320000 * A ^ 6)⁻¹ ≤ 1 / 10 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith [pow_pos hA0 6]
  calc _ = A ^ 5 * Real.exp (-(4 * (1 + K))) * V := by ring
    _ ≤ A ^ 5 * (320000 * A ^ 6)⁻¹ * V := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right a3 hV

/-- The number `δ = 1/400` for large `K`. -/
theorem delta_scalar {A K α : ℝ} (hA : 1 ≤ A) (hα : 1 ≤ α) (hK : 320000 * A ^ 6 ≤ K) : 2 * A ^ 6 * Real.exp (-(α * K)) ≤ (1 / 400 : ℝ) ^ 2 := by
  have hA0 : 0 < A := by linarith
  calc _ ≤ 2 * A ^ 6 * (320000 * A ^ 6)⁻¹ := mul_le_mul_of_nonneg_left (exp_neg_le_inv hα (show 0 < 320000 * A ^ 6 by positivity) hK) (by positivity)
    _ = _ := by field_simp; norm_num

/-- `(r/R)^α = e^{-αK}`. -/
theorem ratio_rpow {r K α : ℝ} (hr : 0 < r) : (r / (r * Real.exp K)) ^ α = Real.exp (-(α * K)) := by
  rw [div_mul_cancel_left₀ hr.ne', ← Real.exp_neg, ← Real.exp_mul]
  congr 1
  ring

/-- **The upper bound of the rate** (line 7672). -/
theorem exists_upper_rate {c₁ c₅ A C : ℝ} (hc : 0 < c₁) (hc' : c₁ ≤ 1 / 8) (hA1 : 1 ≤ A) (hAC : A ≤ C) : ∃ D : ℝ, 1 ≤ D ∧ C ≤ D ∧ ∀ (M : ObsModel) (Rmax r K ω : ℝ), Inputs c₁ c₅ A C M Rmax → 4 * M.s₀ ≤ r → D ≤ K →
    C * (r * Real.exp K) ≤ Rmax → 0 < ω → staticCorr M.N M.ε M.g M.lam r K ω ≤ 1 / 8 →
      ω ≤ D * (1 + K) * (Real.exp (-(M.α * K)) * ((M.cost r).toReal / (M.cost (r * Real.exp K)).toReal)) := by
  obtain ⟨D₁, hD₁, H₁⟩ := exists_slow_energy hc (hc'.trans (by norm_num)) hA1
  have hA : 0 < A := one_pos.trans_le hA1
  have hC : 1 ≤ C := hA1.trans hAC
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨b, hb⟩ : ∃ b, b = 14 / c₁ := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ by positivity
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = 32 * A * (b + 5) := ⟨_, rfl⟩
  have hC₄1 : 1 ≤ C₄ := by nlinarith
  obtain ⟨D₂, hD₂⟩ : ∃ D₂, D₂ = 64 * D₁ * C₄ * C ^ 6 + 2 * D₁ * A + 2 * A ^ 8 := ⟨_, rfl⟩
  have hD₂0 : 0 < D₂ := hD₂ ▸ by positivity
  have hA6 : 1 ≤ A ^ 6 := one_le_pow₀ hA1
  have hA5 : A ^ 5 ≤ A ^ 6 := pow_le_pow_right₀ hA1 (by norm_num)
  refine ⟨D₂ + 32 * C ^ 2 + 320000 * A ^ 6 + C, by nlinarith [sq_nonneg C], by nlinarith [sq_nonneg C], fun M Rmax r K ω I hr hK hR hω hS => ?_⟩
  have hK1 : 32 * C ^ 2 ≤ K := by nlinarith
  have hK2 : 320000 * A ^ 6 ≤ K := by nlinarith [sq_nonneg C]
  have hK0 : 0 < K := by linarith
  obtain ⟨R, hRe⟩ : ∃ R, R = r * Real.exp K := ⟨_, rfl⟩
  rw [← hRe] at hR ⊢
  have hM := I.obs.adm
  have hs := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hrR : r < R := by
    rw [hRe]
    exact lt_mul_of_one_lt_right hr0 (Real.one_lt_exp_iff.2 hK0)
  have hR0 : 0 < R := hr0.trans hrR
  have hAR : A * R ≤ Rmax := (mul_le_mul_of_nonneg_right hAC hR0.le).trans hR
  have hRm := I.obs.R_le hR0.le hAR
  have hRr : R / r = Real.exp K := by rw [hRe]; field_simp
  obtain ⟨hα1, hα2⟩ := GoodRate.alpha_mem hM
  have hq : (r / R) ^ M.α = Real.exp (-(M.α * K)) := hRe ▸ ratio_rpow hr0
  have hr4 : 4 * M.s₀ ≤ R / (32 * C ^ 2) := by
    refine hr.trans ?_
    rw [le_div_iff₀ (by positivity), hRe]
    exact mul_le_mul_of_nonneg_left (hK1.trans (by linarith [Real.add_one_le_exp K])) hr0.le
  obtain ⟨κ, hκ, hκθ, hΓ, hE⟩ := I.exists_rate hr4 hR
  obtain ⟨hV, -⟩ := I.obs.wave_size (hr.trans hrR.le) hAR
  obtain ⟨hN, hNr, hNR⟩ := I.cost_facts hr hrR.le hR
  obtain ⟨-, hNR0, -⟩ := I.cost_facts (hr.trans hrR.le) le_rfl hR
  rw [hRr] at hNR
  -- the pieces of the cutoff
  obtain ⟨l, hl⟩ : ∃ l, l = √(32 * A * (1 + K)) := ⟨_, rfl⟩
  have hl2 : l ^ 2 = 32 * A * (1 + K) := hl ▸ Real.sq_sqrt (by positivity)
  have hl2' : 2 ≤ l := by
    rw [hl]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hle : l ^ 2 / (8 * A) = 4 * (1 + K) := by rw [hl2]; field_simp; ring
  obtain ⟨u, W, h1, h2, h3⟩ := H₁ M Rmax r R κ l (b * (1 + K) * R) (M.cost r).toReal I.obs hr hrR hAR hκ hκθ (by linarith) hNr.le (ENNReal.ofReal_toReal hN).ge
  have hLr : b * (1 + K) * R / r = b * (1 + K) * Real.exp K := by rw [mul_div_assoc, hRr]
  have hLR : c₁ * (b * (1 + K) * R) / (2 * R) = 7 * (1 + K) := by rw [hb]; field_simp; ring
  rw [hLr, hLR, hRr] at h3
  have hδ : 2 * A ^ 6 * (r / R) ^ M.α ≤ (1 / 400 : ℝ) ^ 2 := hq ▸ delta_scalar hA1 (by linarith) hK2
  obtain ⟨hu2, hu4i, hu4, hfu⟩ := slow_mean I.obs hr hrR hAR hδ hκ hΓ h2
  have hb0' := MeanDeriv.isBase_ofReal hM (show M.s₀ < R by linarith) (0 : M.Fld)
  have hEn := (slowPartForm M hM (.ofReal R) 0 hb0' κ hκ (farWave M.N R)).2.2.2.2.2.2.2.2
  have hE0 : 0 ≤ M.energy (.ofReal R) 0 (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) := CostDual.energy_nonneg hM hb0' _
  obtain ⟨f1, f2⟩ := four_prediction I.obs hr hrR hAR
  have k4 := (I.obs.sizes r R hr hrR.le hAR).2.2.2.2.2.1
  have hf := BlockDiffusion.memLp_farPrediction (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR (q := 2) (by norm_num)
  rw [← (BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR).2.2.1] at hf
  obtain ⟨u', W', g1, -, g3, g4, g5⟩ := I.obs.block_cut hc hr hrR hRm hl2' (show 0 ≤ A ^ 4 * farVar M R by positivity) h1 hu4i hu4 hf f1 (f2.trans_eq (by ring))
  rw [hle] at g4 g5
  generalize M.energy (.ofReal R) 0 (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) (M.slowGrad (.ofReal R) 0 κ (farWave M.N R)) = E at *
  generalize farVar M R = V at *
  generalize (M.cost r).toReal = N at *
  generalize (M.cost R).toReal = N' at *
  -- the rate
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(M.α * K)) * (N / N') := ⟨_, rfl⟩
  have hX0 : 0 < X := hX ▸ by positivity
  have hsmall : Real.exp (-(4 * K)) ≤ A * X := hX ▸ exp_le_ratio hα2 hK0.le hNR0 hNR
  have he4 : Real.exp (-(4 * (1 + K))) ≤ Real.exp (-(4 * K)) := Real.exp_le_exp.2 (by linarith)
  have hfu' : 8 / 10 * V ≤ ∫ k, farPrediction M.N M.ε M.g M.lam r R k * u' k ∂blockObsLaw M.N M.ε M.g M.lam r R := by
    have a4 := (abs_le.1 (g4.trans (tail_scalar hA1 hV.le hK2))).1
    linarith
  have a1 : √(Real.log (Real.exp 1 + b * (1 + K) * Real.exp K)) * l ≤ C₄ * (1 + K) := by
    rw [hl, hC₄]
    exact size_scalar hA1 hb0.le hK0.le
  have a2 : N * r ^ M.α * E ≤ 32 * C ^ 6 * V * X := by
    rw [hX]
    refine cost_scalar (ρ' := R ^ M.α) ?_ hNr hNR0 ((mul_le_mul_of_nonneg_right hEn (mul_nonneg (Real.rpow_nonneg hR0.le _) hNR0.le)).trans hE)
    rw [← hq, Real.div_rpow hr0.le hR0.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR0 M.α).ne']
  have a5 : Real.exp (-(7 * (1 + K))) * Real.exp K ^ 3 ≤ A * X := by
    refine le_trans ?_ hsmall
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    linarith
  have hQ := (g5.trans (add_le_add (mul_le_mul_of_nonneg_left h3 zero_le_two) le_rfl)).trans
    (energy_scalar (by linarith) hA.le hK0.le (by linarith) hX0.le hV.le (by positivity) a1 a2 a5 (he4.trans hsmall))
  rw [← hD₂] at hQ
  have hlt := rate_lt hM hr0 hK0 hRe hω (show 0 < D₂ * (1 + K) * X by positivity) hV hS g1 k4 (g3.trans hu2) hfu' hQ
  refine hlt.le.trans ?_
  rw [← hX]
  have : 0 ≤ (32 * C ^ 2 + 320000 * A ^ 6 + C) * ((1 + K) * X) := by positivity
  linarith

end Phi44Eps.Proofs.BlockCostProof
