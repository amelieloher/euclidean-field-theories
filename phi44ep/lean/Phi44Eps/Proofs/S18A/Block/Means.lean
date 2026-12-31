module

public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S18A.Block.Closeness
import Phi44Eps.Proofs.S18A.Block.Facts
import Phi44Eps.Proofs.S18A.Block.Mixture

/-!
# Conditional means in a block

Paper `paper/phi44eps.tex`, lines 7618–7650 (Steps 1 and 2 of the proof of Proposition 18.1). For a function `F` of `η`, with `u(k) = E_{r,k}[F]`: the pairing `E_R[f(h_r) u(h_r)]` is close to `E_R[X_v F]`, where
`f(k) = E_{r,k}[⟨v,φ⟩]`, if `R/r` is large. The closeness is measured by a number `δ` with `2A⁶(r/R)^α ≤ δ²`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

variable {c₁ A Rmax r R δ : ℝ} {M : ObsModel}

theorem measurable_centred (R : ℝ≥0∞) (h b : M.Fld) : Measurable (M.centred R h b) := TwoScale.measurable_centred R h b

/-- The mean over `η` as a mean over the pair. -/
private theorem mean_snd {F : M.Fld → ℝ} (hF : Measurable F) (R : ℝ≥0∞) (k : M.Fld) : ∫ p : M.Fld × M.Fld, F p.2 ∂M.fieldEtaLaw R k = ∫ η, F η ∂M.etaLaw R k := by
  rw [← MeanDeriv.map_snd_fieldEtaLaw, integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]

/-- The conditional mean contracts second and fourth moments. -/
theorem condMean_moments (hM : M.IsAdmissible) (hr : M.s₀ < r) (hrR : r < R) {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw (.ofReal R) 0)) :
    MemLp (fun k => ∫ η, F η ∂M.etaLaw (.ofReal r) k) 2 (blockObsLaw M.N M.ε M.g M.lam r R) ∧
    ∫ k, (∫ η, F η ∂M.etaLaw (.ofReal r) k) ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ ∫ η, F η ^ 2 ∂M.etaLaw (.ofReal R) 0 ∧
    (Integrable (fun η => F η ^ 4) (M.etaLaw (.ofReal R) 0) → Integrable (fun k => (∫ η, F η ∂M.etaLaw (.ofReal r) k) ^ 4) (blockObsLaw M.N M.ε M.g M.lam r R) ∧
      ∫ k, (∫ η, F η ∂M.etaLaw (.ofReal r) k) ^ 4 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ ∫ η, F η ^ 4 ∂M.etaLaw (.ofReal R) 0) := by
  have hle : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hrR.le
  have hb := MeanDeriv.isBase_ofReal hM (hr.trans hrR) (0 : M.Fld)
  have hPo : IsProbabilityMeasure (blockObsLaw M.N M.ε M.g M.lam r R) := ObsVariance.isProbabilityMeasure_obsLaw hM r (.ofReal R) 0
  obtain ⟨κ, hκ, hκe, hmix⟩ := ObsResponse.exists_etaKernel hM hr.le
  have e : M.etaLaw (.ofReal R) 0 = κ ∘ₘ blockObsLaw M.N M.ε M.g M.lam r R := hmix (.ofReal R) 0 hb.chain hle
  rw [e] at hF ⊢
  have h1 := ObsVariance.memLp_mean hF
  have h2 := mean_sq_le hF
  have h3 := fun h => mean_pow_four hF h
  simp only [hκe] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

variable (I : ObsInputs c₁ A M Rmax) (hr : 4 * M.s₀ ≤ r) (hrR : r < R) (hR : A * R ≤ Rmax) (hδ0 : 0 ≤ δ) (hδ : 2 * A ^ 6 * (r / R) ^ M.α ≤ δ ^ 2)

include I hr hrR hR hδ

private theorem close_le : ∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 (farWave M.N R) p.2 - farWave M.N R ⬝ᵥ p.1) ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 ≤ δ ^ 2 * farVar M R := by
  have hs := I.adm.s₀_pos
  have hR0 : 0 < R := by linarith
  have hA : 0 < A := one_pos.trans_le I.one_le
  obtain ⟨hV, -⟩ := I.wave_size (hr.trans hrR.le) hR
  have hα : 0 < M.α := by linarith [(GoodRate.alpha_mem I.adm).1]
  refine (I.close (hr.trans hrR.le) hR).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hδ) hV.le)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos hs hR0).le (div_le_div_of_nonneg_right (by linarith) hR0.le) hα.le) (by positivity)

private theorem defect_le : farVar M R - ∫ h, farPrediction M.N M.ε M.g M.lam r R h ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ δ ^ 2 * farVar M R := by
  have hs := I.adm.s₀_pos
  have hA1 := I.one_le
  obtain ⟨hV, -⟩ := I.wave_size (hr.trans hrR.le) hR
  have h1 := (I.sizes r R hr hrR.le hR).2.2.2.2.2.2
  have hq : 0 ≤ (r / R) ^ M.α := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  refine h1.trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right ?_ hq) hδ) hV.le)
  have h2 : A ^ 1 ≤ A ^ 6 := pow_le_pow_right₀ hA1 (by norm_num)
  linarith [pow_one A, pow_nonneg (zero_le_one.trans hA1) 6]

include hδ0

/-- **The pairing of `f` with a conditional mean** (line 7647). -/
theorem abs_pairing_sub_le {F : M.Fld → ℝ} (hFm : Measurable F) (hF : MemLp F 2 (M.etaLaw (.ofReal R) 0)) :
    |∫ k, farPrediction M.N M.ε M.g M.lam r R k * (∫ η, F η ∂M.etaLaw (.ofReal r) k) ∂blockObsLaw M.N M.ε M.g M.lam r R - ∫ η, M.centred (.ofReal R) 0 (farWave M.N R) η * F η ∂M.etaLaw (.ofReal R) 0| ≤
      2 * δ * √(farVar M R) * √(∫ η, F η ^ 2 ∂M.etaLaw (.ofReal R) 0) := by
  have hM := I.adm
  have hs := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hsr : M.s₀ ≤ r := by linarith
  have hle : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hrR.le
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < R by linarith) (0 : M.Fld)
  have hPo : IsProbabilityMeasure (blockObsLaw M.N M.ε M.g M.lam r R) := ObsVariance.isProbabilityMeasure_obsLaw hM r (.ofReal R) 0
  obtain ⟨v, hv⟩ : ∃ v, v = farWave M.N R := ⟨_, rfl⟩
  obtain ⟨hH, eH⟩ := spin_pair hM hR0 v
  have hX : MemLp (M.centred (.ofReal R) 0 v) 2 (M.etaLaw (.ofReal R) 0) := ObsForm.memLp_centred hM (ObsForm.memLp_obs hM hb) v
  have hX' := MeanDeriv.memLp_comp_snd hX
  have hF' := MeanDeriv.memLp_comp_snd hF
  have eF : ∫ p : M.Fld × M.Fld, F p.2 ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 = ∫ η, F η ^ 2 ∂M.etaLaw (.ofReal R) 0 := mean_snd (hFm.pow_const 2) _ _
  obtain ⟨κ, hκ, hκe, hmix⟩ := ObsVariance.exists_fieldEtaKernel hM hsr
  have e : M.fieldEtaLaw (.ofReal R) 0 = κ ∘ₘ blockObsLaw M.N M.ε M.g M.lam r R := hmix (.ofReal R) 0 hb.chain hle
  -- the covariance given `h_r`
  have h1 : |∫ p : M.Fld × M.Fld, (v ⬝ᵥ p.1) * F p.2 ∂M.fieldEtaLaw (.ofReal R) 0 - ∫ k, farPrediction M.N M.ε M.g M.lam r R k * (∫ η, F η ∂M.etaLaw (.ofReal r) k) ∂blockObsLaw M.N M.ε M.g M.lam r R| ≤
      δ * √(farVar M R) * √(∫ η, F η ^ 2 ∂M.etaLaw (.ofReal R) 0) := by
    have a1 := hH
    have a2 := hF'
    rw [e] at a1 a2
    have a3 := abs_integral_mul_sub_le a1 a2
    rw [← e, eH, eF] at a3
    simp only [hκe, mean_snd hFm, hv, ← farPrediction_eq_mean hM hr0] at a3
    rw [hv]
    refine a3.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq hδ0, ← Real.sqrt_mul (sq_nonneg δ)]
    exact Real.sqrt_le_sqrt (defect_le I hr hrR hR hδ)
  -- the distance of `X_v` and `⟨v,φ⟩`
  have h2 : |∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) * F p.2 ∂M.fieldEtaLaw (.ofReal R) 0| ≤ δ * √(farVar M R) * √(∫ η, F η ^ 2 ∂M.etaLaw (.ofReal R) 0) := by
    have a1 := abs_integral_mul_le_of (hX'.sub hH) hF' (close_le I hr hrR hR hδ |>.trans_eq' (by rw [hv]; rfl)) eF.le
    refine a1.trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0]
  have h3 : ∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) * F p.2 ∂M.fieldEtaLaw (.ofReal R) 0 =
      ∫ η, M.centred (.ofReal R) 0 v η * F η ∂M.etaLaw (.ofReal R) 0 - ∫ p : M.Fld × M.Fld, (v ⬝ᵥ p.1) * F p.2 ∂M.fieldEtaLaw (.ofReal R) 0 := by
    have a1 : ∫ p : M.Fld × M.Fld, M.centred (.ofReal R) 0 v p.2 * F p.2 ∂M.fieldEtaLaw (.ofReal R) 0 = ∫ η, M.centred (.ofReal R) 0 v η * F η ∂M.etaLaw (.ofReal R) 0 :=
      mean_snd (F := fun η => M.centred (.ofReal R) 0 v η * F η) ((measurable_centred _ _ _).mul hFm) _ _
    rw [← a1]
    simp only [sub_mul]
    exact integral_sub (hX'.integrable_mul hF') (hH.integrable_mul hF')
  rw [h3] at h2
  rw [← hv]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The numbers `E_R[X_v²]` and `E_R[f(h_r)²]` are close to `V`, and `E_R[X_v | h_r]` is close to `f(h_r)`. -/
theorem second_moments (hδ1 : δ ≤ 1) : (1 - δ) ^ 2 * farVar M R ≤ ∫ η, M.centred (.ofReal R) 0 (farWave M.N R) η ^ 2 ∂M.etaLaw (.ofReal R) 0 ∧
    ∫ η, M.centred (.ofReal R) 0 (farWave M.N R) η ^ 2 ∂M.etaLaw (.ofReal R) 0 ≤ (1 + δ) ^ 2 * farVar M R ∧
    (1 - δ ^ 2) * farVar M R ≤ ∫ h, farPrediction M.N M.ε M.g M.lam r R h ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ∧
    ∫ k, ((∫ η, M.centred (.ofReal R) 0 (farWave M.N R) η ∂M.etaLaw (.ofReal r) k) - farPrediction M.N M.ε M.g M.lam r R k) ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ δ ^ 2 * farVar M R := by
  have hM := I.adm
  have hs := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hle : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hrR.le
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < R by linarith) (0 : M.Fld)
  have hPo : IsProbabilityMeasure (blockObsLaw M.N M.ε M.g M.lam r R) := ObsVariance.isProbabilityMeasure_obsLaw hM r (.ofReal R) 0
  obtain ⟨hV, -⟩ := I.wave_size (hr.trans hrR.le) hR
  obtain ⟨v, hv⟩ : ∃ v, v = farWave M.N R := ⟨_, rfl⟩
  obtain ⟨V, hVe⟩ : ∃ V, V = farVar M R := ⟨_, rfl⟩
  have h0 := close_le I hr hrR hR hδ
  have h1 := defect_le I hr hrR hR hδ
  obtain ⟨hH, eH⟩ := spin_pair hM hR0 v
  have eH' : ∫ p : M.Fld × M.Fld, (v ⬝ᵥ p.1) ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 = V := by rw [eH, hVe, hv, farVar]
  have hX : MemLp (M.centred (.ofReal R) 0 v) 2 (M.etaLaw (.ofReal R) 0) := ObsForm.memLp_centred hM (ObsForm.memLp_obs hM hb) v
  have hX' := MeanDeriv.memLp_comp_snd hX
  have eX : ∫ p : M.Fld × M.Fld, M.centred (.ofReal R) 0 v p.2 ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 = ∫ η, M.centred (.ofReal R) 0 v η ^ 2 ∂M.etaLaw (.ofReal R) 0 := mean_snd ((measurable_centred _ _ _).pow_const 2) _ _
  rw [← hv, ← hVe] at h0
  rw [← hVe] at h1 hV
  rw [← hv, ← hVe]
  have hd : MemLp (fun p : M.Fld × M.Fld => M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) 2 (M.fieldEtaLaw (.ofReal R) 0) := hX'.sub hH
  have i1 : Integrable (fun p : M.Fld × M.Fld => (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) * (v ⬝ᵥ p.1)) (M.fieldEtaLaw (.ofReal R) 0) := hd.integrable_mul hH
  have hsV := Real.sq_sqrt hV.le
  have h2 : |∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) * (v ⬝ᵥ p.1) ∂M.fieldEtaLaw (.ofReal R) 0| ≤ δ * V := by
    refine (abs_integral_mul_le_of hd hH h0 eH'.le).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0, mul_assoc, ← pow_two, hsV]
  have h3 : ∫ p : M.Fld × M.Fld, M.centred (.ofReal R) 0 v p.2 ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 = V + 2 * ∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) * (v ⬝ᵥ p.1) ∂M.fieldEtaLaw (.ofReal R) 0 +
      ∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 := by
    have i2 : Integrable (fun p : M.Fld × M.Fld => (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) ^ 2) (M.fieldEtaLaw (.ofReal R) 0) := hd.integrable_sq
    have a1 := integral_add (hH.integrable_sq.add (i1.const_mul 2)) i2
    have a2 := integral_add hH.integrable_sq (i1.const_mul 2)
    simp only [Pi.add_apply] at a1
    rw [a2, integral_const_mul, eH'] at a1
    rw [← a1]
    exact integral_congr_ae (.of_forall fun p => by ring)
  have h4 : 0 ≤ ∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 := integral_nonneg fun _ => sq_nonneg _
  rw [eX] at h3
  rw [abs_le] at h2
  refine ⟨?_, ?_, by linarith, ?_⟩
  · -- the lower bound uses the inequality of Cauchy and Schwarz once more
    have h5 := abs_integral_mul_le_of hd hH le_rfl eH'.le
    obtain ⟨q, hq⟩ : ∃ q, q = ∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 := ⟨_, rfl⟩
    rw [← hq] at h0 h3 h4 h5
    have h6 : √q ≤ δ * √V := by
      rw [← Real.sqrt_sq hδ0, ← Real.sqrt_mul (sq_nonneg δ)]
      exact Real.sqrt_le_sqrt h0
    have h7 := Real.sq_sqrt h4
    have h8 := Real.sqrt_nonneg q
    have h9 := Real.sqrt_nonneg V
    rw [abs_le] at h5
    have h10 : (√V - √q) ^ 2 ≤ ∫ η, M.centred (.ofReal R) 0 v η ^ 2 ∂M.etaLaw (.ofReal R) 0 := by nlinarith [h5.1]
    refine le_trans ?_ h10
    have h11 : (1 - δ) * √V ≤ √V - √q := by linarith
    calc (1 - δ) ^ 2 * V = ((1 - δ) * √V) ^ 2 := by rw [mul_pow, hsV]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) h9) h11 2
  · nlinarith [h2.2]
  · obtain ⟨κ, hκ, hκe, hmix⟩ := ObsVariance.exists_fieldEtaKernel hM (show M.s₀ ≤ r by linarith)
    have e : M.fieldEtaLaw (.ofReal R) 0 = κ ∘ₘ blockObsLaw M.N M.ε M.g M.lam r R := hmix (.ofReal R) 0 hb.chain hle
    have a1 := hd
    have b1 := hX'
    have b2 := hH
    rw [e] at a1 b1 b2
    have a2 := mean_sq_le a1
    rw [← e] at a2
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (a2.trans h0)
    filter_upwards [ObsVariance.ae_memLp b1, ObsVariance.ae_memLp b2] with k c1 c2
    have c3 := integral_sub (c1.integrable one_le_two) (c2.integrable one_le_two)
    simp only [hκe] at c3 ⊢
    rw [mean_snd (measurable_centred _ _ _)] at c3
    rw [farPrediction_eq_mean hM hr0, ← hv, ← c3]

omit hδ hδ0

/-- The fourth moment of the prediction. -/
theorem four_prediction : Integrable (fun k => farPrediction M.N M.ε M.g M.lam r R k ^ 4) (blockObsLaw M.N M.ε M.g M.lam r R) ∧
    ∫ k, farPrediction M.N M.ε M.g M.lam r R k ^ 4 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ A ^ 8 * farVar M R ^ 2 := by
  have hM := I.adm
  have hs := hM.s₀_pos
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hb := MeanDeriv.isBase_ofReal hM (show M.s₀ < R by linarith) (0 : M.Fld)
  have hPo : IsProbabilityMeasure (blockObsLaw M.N M.ε M.g M.lam r R) := ObsVariance.isProbabilityMeasure_obsLaw hM r (.ofReal R) 0
  obtain ⟨κ, hκ, hκe, hmix⟩ := ObsVariance.exists_fieldEtaKernel hM (show M.s₀ ≤ r by linarith)
  have e : M.fieldEtaLaw (.ofReal R) 0 = κ ∘ₘ blockObsLaw M.N M.ε M.g M.lam r R := hmix (.ofReal R) 0 hb.chain (ENNReal.ofReal_le_ofReal hrR.le)
  obtain ⟨h1, h2⟩ := I.four_spin (hr.trans hrR.le) hR
  have h3 := (spin_pair hM hR0 (farWave M.N R)).1
  rw [e] at h1 h2 h3
  obtain ⟨h4, h5⟩ := mean_pow_four h3 h1
  simp only [hκe, ← farPrediction_eq_mean hM hr0] at h4 h5
  exact ⟨h4, h5.trans h2⟩

end Phi44Eps.Proofs.BlockCostProof
