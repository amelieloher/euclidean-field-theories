module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Proofs.S16.Noise.Bounds
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Noise.Layer
import Phi44Eps.Proofs.S16.Noise.Mean
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.Variance.Mixture

/-!
# The noise term for fixed `h_ρ`

Paper `paper/phi44eps.tex`, proof of Lemma 16.6 (lines 6404–6437). For fixed `h_ρ = k` let `Y = Y'_v` and `Z = ⟨ζ̂,∇ψ⟩`. The mean of `YZ` is the mean of the conditional covariance given `h_{ρ_{i₀}}` and the mean of
`f_{i₀} E[Z | h_{ρ_{i₀}}]`. The last mean is a sum over the layers `i ≤ i₀` (`fixed_bound`), and each layer is bounded with the integration by parts in `h_{ρ_i}` (`layer_step`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.NoiseLayer

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- The integrand of the bound of one layer: the three terms of e.obs.Q (line 6411), with `b = E[∇ψ | h_s = q]`. -/
@[expose] noncomputable def layerTerm (M : ObsModel) (s s' ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (Y : M.Fld → ℝ) (V : M.Fld → M.Fld) (k k' q : M.Fld) : ℝ≥0∞ :=
  ‖∫ η, Y η ∂M.etaLaw (.ofReal s) q - ∫ η, Y η ∂M.etaLaw (.ofReal s') k'‖ₑ * ‖((M.mobility R * (M.mobility (.ofReal ρ))⁻¹) *ᵥ noiseAt M s ρ R h k q) ⬝ᵥ M.condGrad s V q‖ₑ +
    ‖∫ η, Y η ∂M.etaLaw (.ofReal s) q - ∫ η, Y η ∂M.etaLaw (.ofReal s') k'‖ₑ * ‖(midMat M s s' ρ R *ᵥ noiseAt M s s' R h k' q) ⬝ᵥ M.condGrad s V q‖ₑ +
    .ofReal √((2 * (M.s₀ / ρ) ^ M.α + M.d ρ * M.chi (.ofReal s)) * M.d ρ * sqNorm (M.smooth s *ᵥ M.condGrad s V q) * Var[Y; M.etaLaw (.ofReal s) q])

/-- The mean of `E[Y | h_s] E[Z | h_s]` for the base `(ρ,k)`. -/
private noncomputable def meanProd (M : ObsModel) (s ρ : ℝ) (Y Z : M.Fld → ℝ) (k : M.Fld) : ℝ :=
  ∫ q, (∫ η, Y η ∂M.etaLaw (.ofReal s) q) * ∫ η, Z η ∂M.etaLaw (.ofReal s) q ∂M.obsLaw s (.ofReal ρ) k

theorem isChainBase_ofReal {t : ℝ} (ht : 0 < t) (k : M.Fld) : IsChainBase (.ofReal t) k := ⟨ENNReal.ofReal_pos.2 ht, fun h1 => absurd h1 ENNReal.ofReal_ne_top⟩

/-- The gradient of the mean is square integrable. -/
private theorem memLp_meanGrad (hM : M.IsAdmissible) {s s' : ℝ} (hs : M.s₀ < s) (hss : s ≤ s') {k' : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 2 (M.etaLaw (.ofReal s') k'))
    (hY' : ∀ q, MemLp Y 2 (M.etaLaw (.ofReal s) q)) (hg : ContDiff ℝ 1 fun q => ∫ η, Y η ∂M.etaLaw (.ofReal s) q) (x : TorusSite M.N) :
    MemLp (fun q => M.meanGrad (.ofReal s) Y q x) 2 (M.obsLaw s (.ofReal s') k') := by
  have h0 := hM.s₀_pos
  have hs0 := h0.trans hs
  have hP := isProbabilityMeasure_obsLaw hM s (.ofReal s') k'
  have hK := isMarkovKernel_obsKernel hM M.s₀ hs0
  have eν (q : M.Fld) : M.etaLaw (.ofReal s) q = obsKernel M M.s₀ s q := (obsKernel_apply hM M.s₀ hs0 q).symm
  have hmix : M.etaLaw (.ofReal s') k' = obsKernel M M.s₀ s ∘ₘ M.obsLaw s (.ofReal s') k' := obsLaw_eq_comp hM (isChainBase_ofReal (hs0.trans_le hss) k') h0 hs.le (ENNReal.ofReal_le_ofReal hss)
  have hV := (ObsVariance.total_variance (hmix ▸ hY)).1
  simp only [← eν] at hV
  have hc : Continuous fun q => M.meanGrad (.ofReal s) Y q x := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let e : M.Fld := Pi.single x 1
  let D : ℝ := e ⬝ᵥ ((M.θ • M.mobility (.ofReal s))⁻¹ *ᵥ e) + M.chi (.ofReal s) * (e ⬝ᵥ e)
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ((hV.const_mul D).mono' (hc.pow 2).aestronglyMeasurable (.of_forall fun q => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have key := SmoothGrad.sq_meanGradPair_le hM hs q (MeanDeriv.memLp_comp_snd (hY' q)) e
  have eV : Var[fun p : M.Fld × M.Fld => Y p.2; M.fieldEtaLaw (.ofReal s) q] = Var[Y; M.etaLaw (.ofReal s) q] :=
    (variance_map (μ := M.fieldEtaLaw (.ofReal s) q) (Y := Prod.snd) (hY' q).aestronglyMeasurable.aemeasurable measurable_snd.aemeasurable).symm
  rw [((meanDerivative M hM s q hs).2.1 Y (hY' q)).2.2.1, eV, single_one_dotProduct, Matrix.add_mulVec, dotProduct_add] at key
  exact key.trans (mul_le_mul_of_nonneg_right (add_le_add_right (covAt_form_le hM hs0 q e) _) (variance_nonneg _ _))

/-- **One layer** (Steps 1 and 2 of the proof of Lemma 16.6) for fixed `h_ρ = k`. -/
private theorem layer_step (hM : M.IsAdmissible) {s s' ρ : ℝ} (H : Lengths M s s' ρ R) {k : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 4 (M.etaLaw (.ofReal ρ) k)) {V : M.Fld → M.Fld}
    (hV : ∀ x, MemLp (fun η => V η x) 2 (M.etaLaw (.ofReal ρ) k)) (hZ : MemLp (fun η => M.hatNoise ρ R h k η ⬝ᵥ V η) 2 (M.etaLaw (.ofReal ρ) k)) :
    ‖meanProd M s ρ Y (fun η => M.hatNoise ρ R h k η ⬝ᵥ V η) k - meanProd M s' ρ Y (fun η => M.hatNoise ρ R h k η ⬝ᵥ V η) k‖ₑ ≤
      ∫⁻ k', ∫⁻ q, layerTerm M s s' ρ R h Y V k k' q ∂M.obsLaw s (.ofReal s') k' ∂M.obsLaw s' (.ofReal ρ) k := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H.basic hM
  have hsρ : s < ρ := h2.trans_le H.hρ
  have hPρ := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal ρ) k
  have hbρ := MeanDeriv.isBase_ofReal hM (h1.trans hsρ) k
  have hY2 : MemLp Y 2 (M.etaLaw (.ofReal ρ) k) := hY.mono_exponent (by norm_num)
  have hYq := memLp_of_finer hM h1 hsρ hY2
  have hg := contDiff_mean hM h1 hYq fun q x => memLp_of_finer hM h1 hsρ (memLp_eta_mul hM hbρ hY x) q
  set Z : M.Fld → ℝ := fun η => M.hatNoise ρ R h k η ⬝ᵥ V η with hZdef
  -- the laws as mixtures
  have hP' := isProbabilityMeasure_obsLaw hM s' (.ofReal ρ) k
  have hPs := isProbabilityMeasure_obsLaw hM s (.ofReal ρ) k
  have hK' := isMarkovKernel_obsKernel hM M.s₀ h4
  have hKs := isMarkovKernel_obsKernel hM M.s₀ h3
  have hK := isMarkovKernel_obsKernel hM s h4
  have eν' (q : M.Fld) : M.etaLaw (.ofReal s') q = obsKernel M M.s₀ s' q := (obsKernel_apply hM M.s₀ h4 q).symm
  have eν (q : M.Fld) : M.etaLaw (.ofReal s) q = obsKernel M M.s₀ s q := (obsKernel_apply hM M.s₀ h3 q).symm
  have eκ (q : M.Fld) : M.obsLaw s (.ofReal s') q = obsKernel M s s' q := (obsKernel_apply hM s h4 q).symm
  have mix' : M.etaLaw (.ofReal ρ) k = obsKernel M M.s₀ s' ∘ₘ M.obsLaw s' (.ofReal ρ) k := obsLaw_eq_comp hM hbρ.chain h0 (h1.trans h2).le (ENNReal.ofReal_le_ofReal H.hρ)
  have mixs : M.etaLaw (.ofReal ρ) k = obsKernel M M.s₀ s ∘ₘ M.obsLaw s (.ofReal ρ) k := obsLaw_eq_comp hM hbρ.chain h0 h1.le (ENNReal.ofReal_le_ofReal hsρ.le)
  have mix : M.obsLaw s (.ofReal ρ) k = obsKernel M s s' ∘ₘ M.obsLaw s' (.ofReal ρ) k := obsLaw_eq_comp hM hbρ.chain h3 h2.le (ENNReal.ofReal_le_ofReal H.hρ)
  have mixk (k' : M.Fld) : M.etaLaw (.ofReal s') k' = obsKernel M M.s₀ s ∘ₘ M.obsLaw s (.ofReal s') k' := obsLaw_eq_comp hM (isChainBase_ofReal h4 k') h0 h1.le (ENNReal.ofReal_le_ofReal h2.le)
  -- the two means
  let y (q : M.Fld) : ℝ := ∫ η, Y η ∂M.etaLaw (.ofReal s) q
  let z (q : M.Fld) : ℝ := ∫ η, Z η ∂M.etaLaw (.ofReal s) q
  let y' (q : M.Fld) : ℝ := ∫ η, Y η ∂M.etaLaw (.ofReal s') q
  let z' (q : M.Fld) : ℝ := ∫ η, Z η ∂M.etaLaw (.ofReal s') q
  have ly : MemLp y 2 (M.obsLaw s (.ofReal ρ) k) := by simpa only [y, eν] using ObsResponse.memLp_mean (mixs ▸ hY2)
  have lz : MemLp z 2 (M.obsLaw s (.ofReal ρ) k) := by simpa only [z, eν] using ObsResponse.memLp_mean (mixs ▸ hZ)
  have ly' : MemLp y' 2 (M.obsLaw s' (.ofReal ρ) k) := by simpa only [y', eν'] using ObsResponse.memLp_mean (mix' ▸ hY2)
  have lz' : MemLp z' 2 (M.obsLaw s' (.ofReal ρ) k) := by simpa only [z', eν'] using ObsResponse.memLp_mean (mix' ▸ hZ)
  have iyz : Integrable (fun q => y q * z q) (obsKernel M s s' ∘ₘ M.obsLaw s' (.ofReal ρ) k) := mix ▸ ly.integrable_mul lz
  have e1 : meanProd M s ρ Y Z k = ∫ k', ∫ q, y q * z q ∂M.obsLaw s (.ofReal s') k' ∂M.obsLaw s' (.ofReal ρ) k := by
    simp only [eκ]
    rw [ObsResponse.integral_mean iyz, ← mix]
    rfl
  have i1 : Integrable (fun k' => ∫ q, y q * z q ∂M.obsLaw s (.ofReal s') k') (M.obsLaw s' (.ofReal ρ) k) := by simpa only [eκ] using ObsResponse.integrable_mean iyz
  have ae1 : ∀ᵐ k' ∂M.obsLaw s' (.ofReal ρ) k, MemLp Y 2 (M.etaLaw (.ofReal s') k') := by simpa only [eν'] using ObsResponse.ae_memLp (mix' ▸ hY2)
  have ae2 : ∀ᵐ k' ∂M.obsLaw s' (.ofReal ρ) k, MemLp Z 2 (M.etaLaw (.ofReal s') k') := by simpa only [eν'] using ObsResponse.ae_memLp (mix' ▸ hZ)
  have ae3 : ∀ᵐ k' ∂M.obsLaw s' (.ofReal ρ) k, ∀ x, MemLp (fun η => V η x) 2 (M.etaLaw (.ofReal s') k') :=
    ae_all_iff.2 fun x => by simpa only [eν'] using ObsResponse.ae_memLp (mix' ▸ hV x)
  have e2 : meanProd M s ρ Y Z k - meanProd M s' ρ Y Z k = ∫ k', (∫ q, y q * z q ∂M.obsLaw s (.ofReal s') k' - y' k' * z' k') ∂M.obsLaw s' (.ofReal ρ) k := by
    have i3 : Integrable (fun k' => y' k' * z' k') (M.obsLaw s' (.ofReal ρ) k) := ly'.integrable_mul lz'
    rw [e1, integral_sub i1 i3]
    rfl
  rw [e2]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae1, ae2, ae3] with k' a1 a2 a3
  have hPk := isProbabilityMeasure_obsLaw hM s (.ofReal s') k'
  have hPk' := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s') k'
  have ky : MemLp y 2 (M.obsLaw s (.ofReal s') k') := by simpa only [y, eν] using ObsResponse.memLp_mean (mixk k' ▸ a1)
  have kz : MemLp z 2 (M.obsLaw s (.ofReal s') k') := by simpa only [z, eν] using ObsResponse.memLp_mean (mixk k' ▸ a2)
  have kz' : ∫ q, z q ∂M.obsLaw s (.ofReal s') k' = z' k' := by
    have h7 : Integrable Z (obsKernel M M.s₀ s ∘ₘ M.obsLaw s (.ofReal s') k') := mixk k' ▸ a2.integrable one_le_two
    simp only [z, z', eν]
    rw [ObsResponse.integral_mean h7, ← mixk]
  have key := layer_identity hM h1 h2 a1 hg (memLp_meanGrad hM h1 h2.le a1 hYq hg) a3 (fineMat M s s' ρ R)
    (G := fun q => (M.mobility R * (M.mobility (.ofReal ρ))⁻¹) *ᵥ noiseAt M s ρ R h k q + midMat M s s' ρ R *ᵥ noiseAt M s s' R h k' q) a2
    (fun q η => (congrArg (· ⬝ᵥ V η) (hatNoise_split hM H h k k' q η)).trans (add_dotProduct _ _ _)) (y' k')
  have e3 : ∫ q, y q * z q ∂M.obsLaw s (.ofReal s') k' - y' k' * z' k' = ∫ q, (y q - y' k') * z q ∂M.obsLaw s (.ofReal s') k' := by
    have i2 : Integrable (fun q => y q * z q) (M.obsLaw s (.ofReal s') k') := ky.integrable_mul kz
    simp only [sub_mul]
    rw [integral_sub i2 ((kz.integrable one_le_two).const_mul _), integral_const_mul, kz']
  rw [e3]
  refine (congrArg enorm key).trans_le ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun q => ?_))
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [add_dotProduct, enorm_mul, ← mul_add]
    exact mul_le_mul_right (enorm_add_le _ _) _
  · rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt (sq_deriv_le hM H (hYq q) _))

theorem layerLength_pos {ρ : ℝ} (hρ : 0 < ρ) (i : ℕ) : 0 < layerLength ρ i := mul_pos hρ (Real.exp_pos _)

theorem layerLength_le {ρ : ℝ} (hρ : 0 < ρ) {i j : ℕ} (hij : i ≤ j) : layerLength ρ j ≤ layerLength ρ i :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hij))) hρ.le

/-- The lengths of the layer `i + 1`. -/
theorem lengths_succ {ρ : ℝ} (hρ : 0 < ρ) (hR : .ofReal ρ < R) {i : ℕ} (hi : 4 * M.s₀ ≤ layerLength ρ (i + 1)) : Lengths M (layerLength ρ (i + 1)) (layerLength ρ i) ρ R :=
  ⟨hi, (layerLength_succ ρ i).symm, (layerLength_le hρ (Nat.zero_le i)).trans_eq (layerLength_zero ρ), hR⟩

/-- **The noise term for fixed `h_ρ = k`** (lines 6404–6437). -/
theorem fixed_bound (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 0 < ρ) (hR : .ofReal ρ < R) {k : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 4 (M.etaLaw (.ofReal ρ) k))
    (hY0 : ∫ η, Y η ∂M.etaLaw (.ofReal ρ) k = 0) {V : M.Fld → M.Fld} (hV : ∀ x, MemLp (fun η => V η x) 2 (M.etaLaw (.ofReal ρ) k))
    (hZ : MemLp (fun η => M.hatNoise ρ R h k η ⬝ᵥ V η) 2 (M.etaLaw (.ofReal ρ) k)) (i₀ : ℕ) (hi₀ : 4 * M.s₀ ≤ layerLength ρ i₀) :
    ‖∫ η, Y η * (M.hatNoise ρ R h k η ⬝ᵥ V η) ∂M.etaLaw (.ofReal ρ) k‖ₑ ≤
      ∑ i ∈ Finset.Icc 1 i₀, ∫⁻ k', ∫⁻ q, layerTerm M (layerLength ρ i) (layerLength ρ (i - 1)) ρ R h Y V k k' q ∂M.obsLaw (layerLength ρ i) (.ofReal (layerLength ρ (i - 1))) k'
        ∂M.obsLaw (layerLength ρ (i - 1)) (.ofReal ρ) k +
      ∫⁻ q, .ofReal (√(Var[Y; M.etaLaw (.ofReal (layerLength ρ i₀)) q]) * √(∫ η, (M.hatNoise ρ R h k η ⬝ᵥ V η) ^ 2 ∂M.etaLaw (.ofReal (layerLength ρ i₀)) q)) ∂M.obsLaw (layerLength ρ i₀) (.ofReal ρ) k := by
  have h0 := hM.s₀_pos
  set Z : M.Fld → ℝ := fun η => M.hatNoise ρ R h k η ⬝ᵥ V η with hZdef
  -- the sum over the layers
  have hsum (j : ℕ) : 4 * M.s₀ ≤ layerLength ρ j → ‖meanProd M (layerLength ρ j) ρ Y Z k‖ₑ ≤
      ∑ i ∈ Finset.Icc 1 j, ∫⁻ k', ∫⁻ q, layerTerm M (layerLength ρ i) (layerLength ρ (i - 1)) ρ R h Y V k k' q ∂M.obsLaw (layerLength ρ i) (.ofReal (layerLength ρ (i - 1))) k'
        ∂M.obsLaw (layerLength ρ (i - 1)) (.ofReal ρ) k := by
    induction j with
    | zero =>
      intro _
      have e : M.obsLaw ρ (.ofReal ρ) k = Measure.dirac k := ObsLaws.obsLaw_self hM.param.1 hρ k
      rw [layerLength_zero, meanProd, e, integral_dirac, hY0, zero_mul, enorm_zero]
      exact zero_le
    | succ j ih =>
      intro hj
      have h1 := ih (hj.trans (layerLength_le hρ (Nat.le_succ j)))
      have h2 := layer_step (h := h) hM (lengths_succ hρ hR hj) hY hV hZ
      rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
      rw [← sub_add_cancel (meanProd M (layerLength ρ (j + 1)) ρ Y Z k) (meanProd M (layerLength ρ j) ρ Y Z k), add_comm (∑ _ ∈ _, _)]
      exact (enorm_add_le _ _).trans (add_le_add h2 h1)
  -- the part that is not visible at the last length
  set s := layerLength ρ i₀ with hs
  have hs0 : 0 < s := layerLength_pos hρ i₀
  have h1 : M.s₀ < s := by linarith
  have hsρ : s ≤ ρ := (layerLength_le hρ (Nat.zero_le i₀)).trans_eq (layerLength_zero ρ)
  have hPρ := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal ρ) k
  have hPs := isProbabilityMeasure_obsLaw hM s (.ofReal ρ) k
  have hY2 : MemLp Y 2 (M.etaLaw (.ofReal ρ) k) := hY.mono_exponent (by norm_num)
  have hKs := isMarkovKernel_obsKernel hM M.s₀ hs0
  have eν (q : M.Fld) : M.etaLaw (.ofReal s) q = obsKernel M M.s₀ s q := (obsKernel_apply hM M.s₀ hs0 q).symm
  have mixs : M.etaLaw (.ofReal ρ) k = obsKernel M M.s₀ s ∘ₘ M.obsLaw s (.ofReal ρ) k := obsLaw_eq_comp hM (isChainBase_ofReal hρ k) h0 h1.le (ENNReal.ofReal_le_ofReal hsρ)
  have iYZ : Integrable (fun η => Y η * Z η) (obsKernel M M.s₀ s ∘ₘ M.obsLaw s (.ofReal ρ) k) := mixs ▸ hY2.integrable_mul hZ
  have ly : MemLp (fun q => ∫ η, Y η ∂M.etaLaw (.ofReal s) q) 2 (M.obsLaw s (.ofReal ρ) k) := by simpa only [eν] using ObsResponse.memLp_mean (mixs ▸ hY2)
  have lz : MemLp (fun q => ∫ η, Z η ∂M.etaLaw (.ofReal s) q) 2 (M.obsLaw s (.ofReal ρ) k) := by simpa only [eν] using ObsResponse.memLp_mean (mixs ▸ hZ)
  have e1 : ∫ η, Y η * Z η ∂M.etaLaw (.ofReal ρ) k = meanProd M s ρ Y Z k + ∫ q, (∫ η, Y η * Z η ∂M.etaLaw (.ofReal s) q - (∫ η, Y η ∂M.etaLaw (.ofReal s) q) * ∫ η, Z η ∂M.etaLaw (.ofReal s) q)
      ∂M.obsLaw s (.ofReal ρ) k := by
    have i1 : Integrable (fun q => ∫ η, Y η * Z η ∂M.etaLaw (.ofReal s) q) (M.obsLaw s (.ofReal ρ) k) := by simpa only [eν] using ObsResponse.integrable_mean iYZ
    have i2 : Integrable (fun q => (∫ η, Y η ∂M.etaLaw (.ofReal s) q) * ∫ η, Z η ∂M.etaLaw (.ofReal s) q) (M.obsLaw s (.ofReal ρ) k) := ly.integrable_mul lz
    rw [integral_sub i1 i2]
    have e2 : ∫ q, ∫ η, Y η * Z η ∂M.etaLaw (.ofReal s) q ∂M.obsLaw s (.ofReal ρ) k = ∫ η, Y η * Z η ∂M.etaLaw (.ofReal ρ) k := by
      simp only [eν]
      rw [ObsResponse.integral_mean iYZ, ← mixs]
    rw [e2, meanProd]
    ring
  rw [e1]
  refine (enorm_add_le _ _).trans (add_le_add (hsum i₀ hi₀) ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)))
  have a1 : ∀ᵐ q ∂M.obsLaw s (.ofReal ρ) k, MemLp Y 2 (M.etaLaw (.ofReal s) q) := by simpa only [eν] using ObsResponse.ae_memLp (mixs ▸ hY2)
  have a2 : ∀ᵐ q ∂M.obsLaw s (.ofReal ρ) k, MemLp Z 2 (M.etaLaw (.ofReal s) q) := by simpa only [eν] using ObsResponse.ae_memLp (mixs ▸ hZ)
  filter_upwards [a1, a2] with q h2 h3
  have hPq := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s) q
  have e2 : ∫ η, Y η * Z η ∂M.etaLaw (.ofReal s) q - (∫ η, Y η ∂M.etaLaw (.ofReal s) q) * ∫ η, Z η ∂M.etaLaw (.ofReal s) q = cov[Y, Z; M.etaLaw (.ofReal s) q] := (covariance_eq_sub h2 h3).symm
  rw [e2, Real.enorm_eq_ofReal_abs, ← Real.sqrt_mul (variance_nonneg _ _)]
  refine ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt ((ObsVariance.sq_covariance_le h2 h3).trans (mul_le_mul_of_nonneg_left ?_ (variance_nonneg _ _))))
  exact variance_le_expectation_sq h3.aestronglyMeasurable

end Phi44Eps.Proofs.NoiseLayer
