module

public import Phi44Eps.Statements.S16.Noise
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Identity.Noise
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Noise.Fixed
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels

/-!
# The noise term (Lemma 16.6, e.obs.noise)

Paper `paper/phi44eps.tex`, lines 6385–6437. The bound of `fixed_bound` for fixed `h_ρ` is integrated over `h_ρ`, with `layer_estimate` for each layer and `rest_estimate` for the covariance at the last length.
The function `Y'_v` and the gradient `∇ψ` are given almost everywhere; they are replaced by measurable functions, which changes no term, because all laws of `η` have the same null sets.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

open NoiseLayer

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- `2(s₀/ρ)^α + d_ρχ_s ≤ K(s/ρ)^α`, from `χ_s ≤ C s^α` and `d_ρ ≤ C ρ^{-α}`. -/
private theorem deriv_factor_le (hM : M.IsAdmissible) {m G s ρ : ℝ} (hm : 0 < m) (hs : M.s₀ ≤ s) (hsρ : s ≤ ρ) (hd : m * ρ ^ M.α ≤ (M.d ρ)⁻¹) (hχ : M.chi (.ofReal s) ≤ G * s ^ M.α) :
    2 * (M.s₀ / ρ) ^ M.α + M.d ρ * M.chi (.ofReal s) ≤ (2 + G / m) * (s / ρ) ^ M.α := by
  have h0 := hM.s₀_pos
  have hs0 := h0.trans_le hs
  have hρ := hs0.trans_le hsρ
  have hα : 0 ≤ M.α := by
    change 0 ≤ alphaExp M.ε
    unfold alphaExp
    linarith [hM.ε_nonneg]
  have hρα : 0 < ρ ^ M.α := Real.rpow_pos_of_pos hρ _
  have h1 : (M.s₀ / ρ) ^ M.α ≤ (s / ρ) ^ M.α := Real.rpow_le_rpow (by positivity) (by gcongr) hα
  have h2 : M.d ρ ≤ (m * ρ ^ M.α)⁻¹ := by
    have := inv_anti₀ (by positivity) hd
    rwa [inv_inv] at this
  have h3 : M.d ρ * M.chi (.ofReal s) ≤ (m * ρ ^ M.α)⁻¹ * (G * s ^ M.α) := by
    refine mul_le_mul h2 hχ (SmoothGrad.chi_nonneg hM hs0) (by positivity)
  have h4 : (m * ρ ^ M.α)⁻¹ * (G * s ^ M.α) = G / m * (s / ρ) ^ M.α := by
    rw [Real.div_rpow hs0.le hρ.le]
    field_simp
  rw [h4] at h3
  linarith

/-- The mean `∑ₓ G_s(x)` is at most `C s^α` (e.obs.mass). -/
private theorem chi_le (hM : M.IsAdmissible) {c₁ G s : ℝ} (hc : 0 < c₁) (hs : M.s₀ ≤ s) (h0 : ∀ x, 0 ≤ M.cov (.ofReal s) x 0)
    (h1 : ∑ x, M.cov (.ofReal s) x 0 * Real.exp (8 * c₁ * torusNorm x / s) ≤ G * s ^ M.α) : M.chi (.ofReal s) ≤ G * s ^ M.α := by
  have hs0 : 0 < s := hM.s₀_pos.trans_le hs
  exact (Finset.sum_le_sum fun x _ => le_mul_of_one_le_right (h0 x) (Real.one_le_exp (by have := FiniteSet.torusNorm_nonneg x; positivity))).trans h1

/-- A gradient is almost everywhere equal to a measurable function, for all laws of `η`. -/
private theorem exists_measurable_gradient (hM : M.IsAdmissible) (hb : M.IsBase R h) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (hψ : M.HasGradient R h ψ V) :
    ∃ V' : M.Fld → M.Fld, Measurable V' ∧ (∀ x, MemLp (fun η => V' η x) 2 (M.etaLaw R h)) ∧ (∀ s : ℝ, M.s₀ < s → ∀ q, V =ᵐ[M.etaLaw (.ofReal s) q] V') ∧ M.energy R h V' V' = M.energy R h V V := by
  have hV₂ := TwoScale.memLp_gradient hM hψ
  have eV : V =ᵐ[M.etaLaw R h] fun η x => (hV₂ x).aestronglyMeasurable.mk _ η := by
    filter_upwards [ae_all_iff.2 fun x => (hV₂ x).aestronglyMeasurable.ae_eq_mk] with η h1
    exact funext h1
  refine ⟨_, Measurable.of_eval fun x => (hV₂ x).aestronglyMeasurable.stronglyMeasurable_mk.measurable, fun x => (hV₂ x).ae_eq (hV₂ x).aestronglyMeasurable.ae_eq_mk,
    fun s hs q => (ObsResponse.etaLaw_ac hM (ObsResponse.isBase_ofReal hM hs q) hb).ae_eq eV, integral_congr_ae (eV.mono fun η h1 => by simp only [← h1])⟩

/-- `fixed_bound` for almost every `h_ρ = k`. -/
private theorem ae_fixed_bound (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hρR : .ofReal ρ < R) {κ' : ℝ} (hκ' : 0 < κ') {v : M.Fld → M.Fld} [IsMarkovKernel (obsKernel M M.s₀ ρ)]
    {Y : M.Fld × M.Fld → ℝ} (eY : ∀ᵐ k ∂M.obsLaw ρ R h, M.fast (.ofReal ρ) k κ' (v k) =ᵐ[M.etaLaw (.ofReal ρ) k] fun η => Y (k, η)) {V V' : M.Fld → M.Fld} (mV' : Measurable V')
    (hV' : ∀ x, MemLp (fun η => V' η x) 2 (M.etaLaw R h)) (eV : ∀ k, V =ᵐ[M.etaLaw (.ofReal ρ) k] V')
    (hZ : MemLp (fun p : M.Fld × M.Fld => M.hatNoise ρ R h p.1 p.2 ⬝ᵥ V' p.2) 2 (M.obsLaw ρ R h ⊗ₘ obsKernel M M.s₀ ρ)) {i₀ : ℕ} (hi₀ : 4 * M.s₀ ≤ layerLength ρ i₀) :
    ∀ᵐ k ∂M.obsLaw ρ R h, ‖∫ η, M.noiseIntegrand ρ R h κ' v V k η ∂M.etaLaw (.ofReal ρ) k‖ₑ ≤
      ∑ i ∈ Finset.Icc 1 i₀, ∫⁻ k', ∫⁻ q, layerTerm M (layerLength ρ i) (layerLength ρ (i - 1)) ρ R h (fun η => Y (k, η)) V' k k' q
        ∂M.obsLaw (layerLength ρ i) (.ofReal (layerLength ρ (i - 1))) k' ∂M.obsLaw (layerLength ρ (i - 1)) (.ofReal ρ) k +
      ∫⁻ q, .ofReal (√(Var[fun η => Y (k, η); M.etaLaw (.ofReal (layerLength ρ i₀)) q]) * √(∫ η, (M.hatNoise ρ R h k η ⬝ᵥ V' η) ^ 2 ∂M.etaLaw (.ofReal (layerLength ρ i₀)) q))
        ∂M.obsLaw (layerLength ρ i₀) (.ofReal ρ) k := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hρ' : M.s₀ < ρ := by linarith
  have hP := isProbabilityMeasure_obsLaw hM ρ R h
  have hν (k : M.Fld) : obsKernel M M.s₀ ρ k = M.etaLaw (.ofReal ρ) k := obsKernel_apply hM M.s₀ hρ0 k
  have hmix : M.etaLaw R h = obsKernel M M.s₀ ρ ∘ₘ M.obsLaw ρ R h := obsLaw_eq_comp hM hb.chain h0 hρ'.le hρR.le
  have mZ : Measurable fun p : M.Fld × M.Fld => M.hatNoise ρ R h p.1 p.2 ⬝ᵥ V' p.2 := measurable_hatNoise_dot mV'
  have a1 : ∀ᵐ k ∂M.obsLaw ρ R h, ∀ x, MemLp (fun η => V' η x) 2 (M.etaLaw (.ofReal ρ) k) :=
    ae_all_iff.2 fun x => by
      have h1 := hV' x
      rw [hmix] at h1
      have h2 := ObsResponse.ae_memLp h1
      simp only [hν] at h2
      exact h2
  filter_upwards [eY, a1, (TwoScale.tower hZ.integrable_sq).1] with k h1 h2 h3
  have hbk : M.IsBase (.ofReal ρ) k := ObsResponse.isBase_ofReal hM hρ' k
  rw [hν] at h3
  have h4 : MemLp (fun η => M.hatNoise ρ R h k η ⬝ᵥ V' η) 2 (M.etaLaw (.ofReal ρ) k) := (memLp_two_iff_integrable_sq (mZ.comp measurable_prodMk_left).aestronglyMeasurable).2 h3
  have h5 : MemLp (M.fast (.ofReal ρ) k κ' (v k)) 4 (M.etaLaw (.ofReal ρ) k) := by
    obtain ⟨-, b1, b2⟩ := slowPartMoments M hM _ k hbk κ' hκ' (v k) 4 (by norm_num) (by norm_num)
    exact b1.trans_lt (ENNReal.mul_lt_top (by norm_num) b2)
  have h6 : ∫ η, Y (k, η) ∂M.etaLaw (.ofReal ρ) k = 0 := (integral_congr_ae h1).symm.trans (ObsResponse.integral_fast hM hbk hκ' (v k))
  have h7 : ∫ η, M.noiseIntegrand ρ R h κ' v V k η ∂M.etaLaw (.ofReal ρ) k = ∫ η, Y (k, η) * (M.hatNoise ρ R h k η ⬝ᵥ V' η) ∂M.etaLaw (.ofReal ρ) k := by
    refine integral_congr_ae ?_
    filter_upwards [h1, eV k] with η b1 b2
    rw [ObsModel.noiseIntegrand, b1, b2]
  rw [h7]
  exact fixed_bound hM hρ0 hρR (h5.ae_eq h1) h6 h2 h4 i₀ hi₀

/-- `σ_i²` for the measurable version of `Y'_v`. -/
private theorem sigmaSq_eq {ρ κ' : ℝ} {v : M.Fld → M.Fld} {Y : M.Fld × M.Fld → ℝ}
    (eY : ∀ᵐ k ∂M.obsLaw ρ R h, ∀ s : ℝ, M.s₀ < s → ∀ q, M.fast (.ofReal ρ) k κ' (v k) =ᵐ[M.etaLaw (.ofReal s) q] fun η => Y (k, η)) {i : ℕ} (h1 : M.s₀ < layerLength ρ i)
    (h2 : M.s₀ < layerLength ρ (i - 1)) (w : M.Fld → ℝ) : sigmaSq M (layerLength ρ i) (layerLength ρ (i - 1)) ρ R h Y w = M.layerSigmaSq ρ R h κ' v w i := by
  refine lintegral_congr_ae (eY.mono fun k h3 => lintegral_congr fun k' => lintegral_congr fun q => ?_)
  have e1 := h3 _ h1 q
  have e2 := h3 _ h2 k'
  rw [ObsModel.layerMean, ObsModel.layerMean, ObsModel.layerVar, integral_congr_ae e1, integral_congr_ae e2, variance_congr e1]

/-- **Lemma 16.6, The noise term** (`Phi44Eps.NoiseTermBound.Stmt`, e.obs.noise, line 6389). -/
theorem noiseTermBound : Phi44Eps.NoiseTermBound.Stmt := by
  obtain ⟨m, hm, _, _, hdb⟩ := SmoothGrad.exists_d_inv_bounds
  refine MobilityBounds.forObsSettings_of obsMass obsMass fun c₁ G _ hc _ hG _ => ⟨3 + √(2 + G / m), by positivity, fun M _ Rmax hM _ _ hmass _ => ?_⟩
  intro R h hR ρ hρ hρR hρm κ' hκ' v hv ψ V hψ i₀ hi₀ w hw
  have h0 := hM.s₀_pos
  have hb := hR.base
  have hρ0 : 0 < ρ := by linarith
  have hρ' : M.s₀ < ρ := by linarith
  have hP := isProbabilityMeasure_obsLaw hM ρ R h
  have hνM := isMarkovKernel_obsKernel hM M.s₀ hρ0
  have hν (k : M.Fld) : obsKernel M M.s₀ ρ k = M.etaLaw (.ofReal ρ) k := obsKernel_apply hM M.s₀ hρ0 k
  obtain ⟨V', mV', hV', eV, eE⟩ := exists_measurable_gradient hM hb hψ
  obtain ⟨Y₀, Y, hY₀, eY₀, mY, eY⟩ := exists_measurable_fast hM hρ hκ' hv
  obtain ⟨hZ, hZ'⟩ := TwoScale.memLp_hatNoise hM hb (by linarith) hρR hν mV' hV'
  have hT := TwoScale.tower_of hν hP (f := M.noiseIntegrand ρ R h κ' v V) (hY₀.integrable_mul hZ) fun k => by
    filter_upwards [eY₀ k, eV ρ hρ' k] with η h1 h2
    rw [ObsModel.noiseIntegrand, h1, h2]
    rfl
  refine ⟨hT.1, ?_⟩
  have hl {i : ℕ} (hi : i ≤ i₀) : 4 * M.s₀ ≤ layerLength ρ i := hi₀.trans (layerLength_le hρ0 hi)
  have hl' {i : ℕ} (hi : i ≤ i₀) : M.s₀ < layerLength ρ i := by linarith [hl hi]
  have hsρ (i : ℕ) : layerLength ρ i ≤ ρ := (layerLength_le hρ0 (Nat.zero_le i)).trans_eq (layerLength_zero ρ)
  have hL {i : ℕ} (hi : i ∈ Finset.Icc 1 i₀) : Lengths M (layerLength ρ i) (layerLength ρ (i - 1)) ρ R := by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact lengths_succ hρ0 hρR (hl h2)
  have hfix := ae_fixed_bound hM hb hρ hρR hκ' (eY.mono fun k h1 => h1 ρ hρ' k) mV' hV' (eV ρ hρ') hZ hi₀
  rw [← Real.enorm_eq_ofReal_abs, ObsModel.noiseTerm, ObsModel.towerMean]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae hfix).trans ?_)
  have mL (i : ℕ) (hi : i ∈ Finset.Icc 1 i₀) := measurable_lintegral_layerTerm (h := h) hM (hL hi) mY mV'
  rw [lintegral_add_left (Finset.measurable_sum _ mL), lintegral_finsetSum _ mL]
  refine add_le_add ?_ ?_
  · -- the layers
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨-, g1, g2⟩ := hmass (layerLength ρ i) (hl' hi2).le ((hsρ i).trans hρm)
    have hK := deriv_factor_le hM hm (hl' hi2).le (hsρ i) (hdb M hM ρ hρ0).1 (chi_le hM hc (hl' hi2).le g1 g2)
    have eC : M.condGrad (layerLength ρ i) V' = M.condGrad (layerLength ρ i) V := funext fun q => funext fun x => integral_congr_ae ((eV _ (hl' hi2) q).mono fun η h1 => (congrFun h1 x).symm)
    have eW : M.weightedGradSq (layerLength ρ i) R h (w i) V' = M.weightedGradSq (layerLength ρ i) R h (w i) V := by rw [ObsModel.weightedGradSq, ObsModel.weightedGradSq, eC]
    rw [← sigmaSq_eq eY (hl' hi2) (hl' (show i - 1 ≤ i₀ by omega)), ← eW]
    exact layer_estimate hM (hL hi) hb.chain (by positivity) hK mY mV' (hw i hi).1 (hw i hi).2
  · -- the covariance at the last length
    refine (rest_estimate hM (hl' le_rfl).le (hsρ i₀) mY (measurable_hatNoise_dot mV') hZ hZ').trans (le_of_eq ?_)
    have e1 : ∫⁻ k, ∫⁻ q, .ofReal (Var[fun η => Y (k, η); M.etaLaw (.ofReal (layerLength ρ i₀)) q]) ∂M.obsLaw (layerLength ρ i₀) (.ofReal ρ) k ∂M.obsLaw ρ R h =
        M.layerVarMean ρ R h κ' v (fun _ => 1) i₀ := by
      refine lintegral_congr_ae (eY.mono fun k h1 => ?_)
      simp only [ENNReal.ofReal_one, one_mul]
      refine lintegral_congr fun q => ?_
      rw [ObsModel.layerVar, variance_congr (h1 _ (hl' le_rfl) q)]
    rw [e1, eE, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_mul (mul_nonneg zero_le_two (d_nonneg hM hρ0))]
    congr 1
    ring

end Phi44Eps.Proofs
