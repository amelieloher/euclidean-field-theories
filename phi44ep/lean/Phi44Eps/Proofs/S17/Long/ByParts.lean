module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Proofs.S16.Noise.Kernels
public import Phi44Eps.Proofs.S17.Long.Smooth
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.ByParts
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Noise.Fixed
import Phi44Eps.Proofs.S16.Noise.Mean
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Main
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S9.Chain.Coarse

/-!
# The exact identity for the comparison function

Paper `paper/phi44eps.tex`, proof of Lemma 17.7, Step 1 (lines 7318–7331, e.junc.exact). The paper tests the equation of `U_b` with a function in the form domain. Here the same identity is obtained in two layers. For
every `h_s = q` the weak equation with the constant test function gives `κ E_{s,q}[Y_b] = E_{s,q}[⟨ζ̂,∇U_b⟩]` (`mean_fast`). The noise `ζ̂` is a linear function of a Gaussian vector which is independent of `η`, and an
integration by parts in this vector gives `κ E[g E[Y_b|h_s]] = E[⟨D_{s,R} E[∇U_b|h_s], ∂g⟩]` (`pairing_fast`). In the same way `E[g ⟨b, h_s-h-D_{s,R}m_s(h_s)⟩] = E[⟨D_{s,R}b, ∂g⟩]` (`pairing_noise`).
With `g = f_s` the difference is `exact_identity`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

open NoiseLayer

/-- Gaussian integration by parts in `z` for a function `g(T(η) + z)` times `⟨Lz, V(η)⟩`. -/
private theorem gaussian_layer {X : Type} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] {C : Matrix X X ℝ} (hC : C.PosSemidef) {T : (X → ℝ) → X → ℝ}
    {g : (X → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (L : Matrix X X ℝ) {V : (X → ℝ) → X → ℝ} (hV₂ : ∀ x, MemLp (fun η => V η x) 2 μ)
    (hg₂ : MemLp (fun p : (X → ℝ) × (X → ℝ) => g (T p.1 + p.2)) 2 (μ.prod (centredGaussian C)))
    (hd : ∀ x, MemLp (fun p : (X → ℝ) × (X → ℝ) => spinGradient g (T p.1 + p.2) x) 2 (μ.prod (centredGaussian C))) :
    Integrable (fun p : (X → ℝ) × (X → ℝ) => g (T p.1 + p.2) * ((L *ᵥ p.2) ⬝ᵥ V p.1)) (μ.prod (centredGaussian C)) ∧
      Integrable (fun p : (X → ℝ) × (X → ℝ) => ((C * Lᵀ) *ᵥ V p.1) ⬝ᵥ spinGradient g (T p.1 + p.2)) (μ.prod (centredGaussian C)) ∧
      ∫ p, g (T p.1 + p.2) * ((L *ᵥ p.2) ⬝ᵥ V p.1) ∂μ.prod (centredGaussian C) = ∫ p, ((C * Lᵀ) *ᵥ V p.1) ⬝ᵥ spinGradient g (T p.1 + p.2) ∂μ.prod (centredGaussian C) := by
  have hz : MemLp (fun p : (X → ℝ) × (X → ℝ) => (L *ᵥ p.2) ⬝ᵥ V p.1) 2 (μ.prod (centredGaussian C)) := by
    refine memLp_finsetSum _ fun x _ => ?_
    refine (TwoScale.memLp_mul_prod (hV₂ x) (GaussianParts.memLp_dotProduct C (L x))).ae_eq (.of_forall fun p => ?_)
    exact mul_comm _ _
  have hW (x : X) : MemLp (fun p : (X → ℝ) × (X → ℝ) => ((C * Lᵀ) *ᵥ V p.1) x) 2 (μ.prod (centredGaussian C)) := by
    refine memLp_finsetSum _ fun y _ => ?_
    exact ((hV₂ y).comp_fst (centredGaussian C)).const_mul _
  have i1 : Integrable (fun p : (X → ℝ) × (X → ℝ) => g (T p.1 + p.2) * ((L *ᵥ p.2) ⬝ᵥ V p.1)) (μ.prod (centredGaussian C)) := hg₂.integrable_mul hz
  have i2 : Integrable (fun p : (X → ℝ) × (X → ℝ) => ((C * Lᵀ) *ᵥ V p.1) ⬝ᵥ spinGradient g (T p.1 + p.2)) (μ.prod (centredGaussian C)) :=
    integrable_finsetSum _ fun x _ => (hW x).integrable_mul (hd x)
  refine ⟨i1, i2, ?_⟩
  rw [integral_prod _ i1, integral_prod _ i2]
  have hgc : Continuous fun z => spinGradient g z := continuous_pi fun x => (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have s2 : ∀ᵐ η ∂μ, ∀ x, Integrable (fun z => spinGradient g (T η + z) x ^ 2) (centredGaussian C) := ae_all_iff.2 fun x => (hd x).integrable_sq.prod_right_ae
  refine integral_congr_ae ?_
  filter_upwards [hg₂.integrable_sq.prod_right_ae, s2] with η h1 h2
  have m1 : MemLp (fun z => g (T η + z)) 2 (centredGaussian C) := (memLp_two_iff_integrable_sq (by exact (hg.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)).2 h1
  have m2 (x : X) : MemLp (fun z => spinGradient g (T η + z) x) 2 (centredGaussian C) :=
    (memLp_two_iff_integrable_sq (((continuous_apply x).comp (hgc.comp (continuous_const.add continuous_id))).aestronglyMeasurable)).2 (h2 x)
  have e (z : X → ℝ) : spinGradient (fun z => g (T η + z)) z = spinGradient g (T η + z) := by
    funext x
    simp only [spinGradient, fderiv_comp_add_left]
  have key := (gaussianByParts X C (Lᵀ *ᵥ V η) (fun z => g (T η + z)) hC (hg.comp (contDiff_const.add contDiff_id)) m1 (by
    simp only [e]
    exact memLp_finsetSum _ fun x _ => (m2 x).const_mul _)).2
  simp only [e, Matrix.mulVec_mulVec] at key
  rw [← key]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change g (T η + z) * ((L *ᵥ z) ⬝ᵥ V η) = ((Lᵀ *ᵥ V η) ⬝ᵥ z) * g (T η + z)
  rw [mul_comm, dotProduct_comm (L *ᵥ z), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

variable {M : ObsModel}

/-- The gradient of the mean is square integrable. -/
theorem memLp_meanGrad (hM : M.IsAdmissible) {s s' : ℝ} (hs : M.s₀ < s) (hss : s ≤ s') {k' : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 2 (M.etaLaw (.ofReal s') k'))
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

/-- **The integration by parts in the noise of `h_s`.** -/
theorem layer_noise (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s < R) {h : M.Fld} {g : M.Fld → ℝ} (hg : ContDiff ℝ 1 g) (hg₂ : MemLp g 2 (M.obsLaw s (.ofReal R) h))
    (hd : ∀ x, MemLp (fun q => spinGradient g q x) 2 (M.obsLaw s (.ofReal R) h)) {V : M.Fld → M.Fld} (hV₂ : ∀ x, MemLp (fun η => V η x) 2 (M.etaLaw (.ofReal R) h)) (L : M.Mat) :
    ∫ q, g q * ∫ η, (L *ᵥ noiseAt M M.s₀ s (.ofReal R) h q η) ⬝ᵥ V η ∂M.etaLaw (.ofReal s) q ∂M.obsLaw s (.ofReal R) h =
      ∫ q, ((backCov M M.s₀ s (.ofReal R) * Lᵀ) *ᵥ M.condGrad s V q) ⬝ᵥ spinGradient g q ∂M.obsLaw s (.ofReal R) h := by
  have h0 := hM.s₀_pos
  have hs0 := h0.trans hs
  have hs0' := hs0.trans hsR
  have hb : IsChainBase (.ofReal R) h := isChainBase_ofReal hs0' h
  have hle : ENNReal.ofReal s ≤ .ofReal R := ENNReal.ofReal_le_ofReal hsR.le
  set μ := M.obsLaw s (.ofReal R) h with hμ
  set ν := obsKernel M M.s₀ s with hν
  have hP : IsProbabilityMeasure μ := isProbabilityMeasure_obsLaw hM _ _ _
  have hK : IsMarkovKernel ν := isMarkovKernel_obsKernel hM _ hs0
  have hP' : IsProbabilityMeasure (M.etaLaw (.ofReal R) h) := isProbabilityMeasure_obsLaw hM _ _ _
  have eν (q : M.Fld) : M.etaLaw (.ofReal s) q = ν q := (obsKernel_apply hM M.s₀ hs0 q).symm
  have hmix : M.etaLaw (.ofReal R) h = ν ∘ₘ μ := obsLaw_eq_comp hM hb h0 hs.le hle
  have hback := compProd_backward hM hb h0 hs hle
  set C := backCov M M.s₀ s (.ofReal R) with hC
  have hCp : C.PosSemidef := backCov_posSemidef hM hb h0 hs hle
  let W : M.Mat := M.window s (.ofReal R) * (M.window M.s₀ (.ofReal R))⁻¹
  let T : M.Fld → M.Fld := fun η => h + W *ᵥ (η - h)
  let Ψ : M.Fld × M.Fld → M.Fld × M.Fld := fun p => (T p.1 + p.2, p.1)
  have hT : Measurable T := by fun_prop
  have hΨ : Measurable Ψ := by fun_prop
  replace hback : μ ⊗ₘ ν = ((M.etaLaw (.ofReal R) h).prod (centredGaussian C)).map Ψ := hback
  have hnoise (η z : M.Fld) : noiseAt M M.s₀ s (.ofReal R) h (T η + z) η = z := by
    simp only [noiseAt, T, W]
    abel
  have a1 : MemLp (fun p : M.Fld × M.Fld => g p.1) 2 (μ ⊗ₘ ν) := TwoScale.memLp_fst hg₂
  have a2 (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => spinGradient g p.1 x) 2 (μ ⊗ₘ ν) := TwoScale.memLp_fst (hd x)
  have a4 (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => V p.2 x) 2 (μ ⊗ₘ ν) := TwoScale.memLp_snd (f := fun η => V η x) (hmix ▸ hV₂ x)
  have b1 : MemLp (fun p : M.Fld × M.Fld => g (T p.1 + p.2)) 2 ((M.etaLaw (.ofReal R) h).prod (centredGaussian C)) := by
    have h1 := a1
    rw [hback] at h1
    exact h1.comp_of_map hΨ.aemeasurable
  have b2 (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => spinGradient g (T p.1 + p.2) x) 2 ((M.etaLaw (.ofReal R) h).prod (centredGaussian C)) := by
    have h1 := a2 x
    rw [hback] at h1
    exact h1.comp_of_map hΨ.aemeasurable
  obtain ⟨c1, c2, c3⟩ := gaussian_layer hCp hg L hV₂ b1 b2
  have hZm : AEStronglyMeasurable (fun p : M.Fld × M.Fld => g p.1 * ((L *ᵥ noiseAt M M.s₀ s (.ofReal R) h p.1 p.2) ⬝ᵥ V p.2)) (μ ⊗ₘ ν) := by
    refine a1.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum _ fun x _ => AEStronglyMeasurable.mul ?_ (a4 x).aestronglyMeasurable)
    exact ((measurable_pi_apply x).comp ((GaussianParts.measurable_mulVec L).comp (measurable_noiseAt M _ _ _ _))).aestronglyMeasurable
  have i1 : Integrable (fun p : M.Fld × M.Fld => g p.1 * ((L *ᵥ noiseAt M M.s₀ s (.ofReal R) h p.1 p.2) ⬝ᵥ V p.2)) (μ ⊗ₘ ν) := by
    rw [hback] at hZm ⊢
    refine (integrable_map_measure hZm hΨ.aemeasurable).2 (c1.congr (.of_forall fun p => ?_))
    simp only [Function.comp_apply, Ψ, hnoise]
  have i3 : Integrable (fun p : M.Fld × M.Fld => ((C * Lᵀ) *ᵥ V p.2) ⬝ᵥ spinGradient g p.1) (μ ⊗ₘ ν) :=
    integrable_finsetSum _ fun x _ => MemLp.integrable_mul (memLp_finsetSum _ fun y _ => (a4 y).const_mul _) (a2 x)
  have e1 : ∫ p, g p.1 * ((L *ᵥ noiseAt M M.s₀ s (.ofReal R) h p.1 p.2) ⬝ᵥ V p.2) ∂(μ ⊗ₘ ν) = ∫ p, ((C * Lᵀ) *ᵥ V p.2) ⬝ᵥ spinGradient g p.1 ∂(μ ⊗ₘ ν) := by
    have h1 := i3.aestronglyMeasurable
    rw [hback] at hZm h1 ⊢
    rw [integral_map hΨ.aemeasurable hZm, integral_map hΨ.aemeasurable h1]
    simp only [Ψ, hnoise]
    exact c3
  obtain ⟨-, -, t0⟩ := TwoScale.tower i1
  obtain ⟨-, -, t3⟩ := TwoScale.tower i3
  have hVae : ∀ᵐ q ∂μ, ∀ x, Integrable (fun η => V η x) (ν q) := ae_all_iff.2 fun x => (ObsResponse.ae_memLp (hmix ▸ hV₂ x)).mono fun q hq => hq.integrable one_le_two
  rw [← t0, ← t3] at e1
  simp only [integral_const_mul] at e1
  simp only [eν]
  refine e1.trans (integral_congr_ae ?_)
  filter_upwards [hVae] with q hq
  have h1 (w : M.Fld) : ((C * Lᵀ) *ᵥ w) ⬝ᵥ spinGradient g q = ((C * Lᵀ)ᵀ *ᵥ spinGradient g q) ⬝ᵥ w := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [h1]
  simp only [dotProduct]
  rw [integral_finsetSum _ fun x _ => (hq x).const_mul _]
  simp only [integral_const_mul, ObsModel.condGrad, eν]

/-- The covariance of `ζ̂` with the noise of `h_s` is `D_{s,R}`. -/
theorem backCov_mul_transpose (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s < R) :
    backCov M M.s₀ s (.ofReal R) * (M.mobility (.ofReal R) * (M.mobility (.ofReal s))⁻¹)ᵀ = M.window s (.ofReal R) := by
  have h0 := hM.s₀_pos
  have hs0 := h0.trans hs
  have hθ := (ObsLaws.θ_pos hM).ne'
  have hε1 : M.ε < 1 := by linarith [hM.ε_le]
  have hP : (M.window M.s₀ (.ofReal s)).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg hε1 h0 ((ENNReal.ofReal_lt_ofReal_iff hs0).2 hs)
  have hT : (M.window M.s₀ (.ofReal R)).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg hε1 h0 ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsR)).2 (hs.trans hsR))
  have uP := ObsLaws.isUnit_det hP
  have uT := ObsLaws.isUnit_det hT
  have hadd : M.window M.s₀ (.ofReal R) = M.window M.s₀ (.ofReal s) + M.window s (.ofReal R) := Chain.window_add M.ε M.s₀ hs0 _
  have eT : (M.window M.s₀ (.ofReal R))ᵀ = M.window M.s₀ (.ofReal R) := window_symm hM h0 (ENNReal.ofReal_le_ofReal (hs.trans hsR).le)
  have eP : (M.window M.s₀ (.ofReal s))ᵀ = M.window M.s₀ (.ofReal s) := window_symm hM h0 (ENNReal.ofReal_le_ofReal hs.le)
  have hPT : Commute (M.window M.s₀ (.ofReal s)) (M.window M.s₀ (.ofReal R)) := ObsLaws.commute_window _ _ _ _
  have c1 : (M.window M.s₀ (.ofReal R))⁻¹ * (M.window M.s₀ (.ofReal s))⁻¹ = (M.window M.s₀ (.ofReal s))⁻¹ * (M.window M.s₀ (.ofReal R))⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hPT.eq]
  have e1 : M.mobility (.ofReal R) * (M.mobility (.ofReal s))⁻¹ = M.window M.s₀ (.ofReal R) * (M.window M.s₀ (.ofReal s))⁻¹ := by
    rw [ObsModel.mobility, ObsModel.mobility, ObsLaws.inv_smul_smul uP hθ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hθ, one_smul]
  rw [e1, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, eT, eP, backCov, ObsLaws.mul_one_sub uT hadd, Matrix.mul_assoc, ← Matrix.mul_assoc _ (M.window M.s₀ (.ofReal s))⁻¹, c1,
    Matrix.mul_assoc (M.window M.s₀ (.ofReal s))⁻¹, Matrix.nonsing_inv_mul _ uT, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uP, Matrix.mul_one]

/-- **The equation of `U_b` tested with the constant one**, for the law given `h_s = q` (line 7322): `κ E_{s,q}[Y_b] = E_{s,q}[⟨ζ̂,∇U_b⟩]`. -/
theorem mean_fast (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s < R) (h b : M.Fld) (κ : ℝ) (q : M.Fld) :
    κ * ∫ η, M.fast (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) q = ∫ η, M.hatNoise s (.ofReal R) h q η ⬝ᵥ M.slowGrad (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) q := by
  have hs0 := hM.s₀_pos.trans hs
  have hb := MeanDeriv.isBase_ofReal hM (hs.trans hsR) h
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s) q
  have hz (y : TorusSite M.N) (η : M.Fld) : spinGradient (fun _ : M.Fld => (1 : ℝ)) η y = 0 := by simp [spinGradient]
  have h1 := smoothInFormDomain M hM (.ofReal s) q (MeanDeriv.isBase_ofReal hM hs q) (fun _ => 1) contDiff_const (memLp_const 1) fun y => by
    simp only [hz]
    exact memLp_const 0
  have h2 := TwoScale.integral_byParts hM hb hs ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsR)).2 hsR) κ b q h1
  have hz' (η : M.Fld) : M.θ • spinGradient (fun _ : M.Fld => (1 : ℝ)) η = 0 := by
    funext y
    simp [hz y η]
  simp only [hz', Matrix.mulVec_zero, dotProduct_zero, zero_add, one_mul, mul_one] at h2
  exact h2.symm

/-- **The pairing with the mean of the fast part**: `κ E[g E[Y_b|h_s]] = E[⟨D_{s,R}E[∇U_b|h_s], ∂g⟩]`. -/
theorem pairing_fast (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s < R) {h : M.Fld} {g : M.Fld → ℝ} (hg : ContDiff ℝ 1 g) (hg₂ : MemLp g 2 (M.obsLaw s (.ofReal R) h))
    (hd : ∀ x, MemLp (fun q => spinGradient g q x) 2 (M.obsLaw s (.ofReal R) h)) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) :
    κ * ∫ q, g q * ∫ η, M.fast (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) q ∂M.obsLaw s (.ofReal R) h =
      ∫ q, (M.window s (.ofReal R) *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ b) q) ⬝ᵥ spinGradient g q ∂M.obsLaw s (.ofReal R) h := by
  have hb := MeanDeriv.isBase_ofReal hM (hs.trans hsR) h
  have h1 := layer_noise hM hs hsR hg hg₂ hd (fun x => TwoScale.memLp_gradient hM (ObsForm.slow_hasGradient hM hb hκ b) x) (M.mobility (.ofReal R) * (M.mobility (.ofReal s))⁻¹)
  rw [backCov_mul_transpose hM hs hsR] at h1
  rw [← h1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change κ * (g q * _) = g q * _
  rw [mul_left_comm, mean_fast hM hs hsR]
  rfl

/-- The model with the length `t` in the place of `s₀`. -/
@[expose] def rebase (M : ObsModel) (t : ℝ) : ObsModel := { M with s₀ := t }

theorem rebase_isAdmissible (hM : M.IsAdmissible) {t : ℝ} (ht : 0 < t) : (rebase M t).IsAdmissible := ⟨hM.ε_nonneg, hM.ε_le, hM.param, ht⟩

/-- **The pairing with the noise**: `E[g ⟨b, h_s-h-D_{s,R}m_s(h_s)⟩] = E[⟨D_{s,R}b, ∂g⟩]`, since `h_s = h + D_{s,R}φ + ζ_s` and `E[φ|h_s] = m_s(h_s)`. -/
theorem pairing_noise (hM : M.IsAdmissible) {s R : ℝ} (hs : 0 < s) (hsR : s < R) {h : M.Fld} {g : M.Fld → ℝ} (hg : ContDiff ℝ 1 g) (hg₂ : MemLp g 2 (M.obsLaw s (.ofReal R) h))
    (hd : ∀ x, MemLp (fun q => spinGradient g q x) 2 (M.obsLaw s (.ofReal R) h)) (b : M.Fld) :
    ∫ q, g q * (b ⬝ᵥ (q - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) q)) ∂M.obsLaw s (.ofReal R) h =
      ∫ q, (M.window s (.ofReal R) *ᵥ b) ⬝ᵥ spinGradient g q ∂M.obsLaw s (.ofReal R) h := by
  have hM' : (rebase M s).IsAdmissible := rebase_isAdmissible hM hs
  have hb : (rebase M s).IsBase (.ofReal R) h := MeanDeriv.isBase_ofReal hM' hsR h
  have hD : (M.window s (.ofReal R)).PosSemidef := ObsLaws.posSemidef_window (N := M.N) hM.ε_nonneg hM.ε_le hs (ENNReal.ofReal_le_ofReal hsR.le)
  set D : M.Mat := M.window s (.ofReal R) with hDdef
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw hM (.ofReal R) h
  let T : M.Fld → M.Fld := fun φ => h + D *ᵥ φ
  let Ψ : M.Fld × M.Fld → M.Fld × M.Fld := fun p => (p.1, T p.1 + p.2)
  have hΨ : Measurable Ψ := by fun_prop
  have hlaw : M.pairLaw s (.ofReal R) h = ((M.spinLaw (.ofReal R) h).prod (centredGaussian D)).map Ψ := rfl
  have hobs : M.obsLaw s (.ofReal R) h = ((M.spinLaw (.ofReal R) h).prod (centredGaussian D)).map fun p => T p.1 + p.2 := by
    change (M.pairLaw s (.ofReal R) h).map Prod.snd = _
    rw [hlaw, Measure.map_map measurable_snd hΨ]
    rfl
  have hΦ : Measurable fun p : M.Fld × M.Fld => T p.1 + p.2 := by fun_prop
  have b1 : MemLp (fun p : M.Fld × M.Fld => g (T p.1 + p.2)) 2 ((M.spinLaw (.ofReal R) h).prod (centredGaussian D)) := by
    have h1 := hg₂
    rw [hobs] at h1
    exact h1.comp_of_map hΦ.aemeasurable
  have b2 (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => spinGradient g (T p.1 + p.2) x) 2 ((M.spinLaw (.ofReal R) h).prod (centredGaussian D)) := by
    have h1 := hd x
    rw [hobs] at h1
    exact h1.comp_of_map hΦ.aemeasurable
  obtain ⟨c1, -, c3⟩ := gaussian_layer hD hg 1 (V := fun _ => b) (fun x => memLp_const _) b1 b2
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mulVec] at c1 c3
  have hgc : Continuous fun q => spinGradient g q := continuous_pi fun x => (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have e3 : ∫ p, (D *ᵥ b) ⬝ᵥ spinGradient g (T p.1 + p.2) ∂(M.spinLaw (.ofReal R) h).prod (centredGaussian D) = ∫ q, (D *ᵥ b) ⬝ᵥ spinGradient g q ∂M.obsLaw s (.ofReal R) h := by
    rw [hobs, integral_map hΦ.aemeasurable]
    exact (continuous_const.dotProduct hgc).aestronglyMeasurable
  rw [← e3, ← c3]
  have hu (p : M.Fld × M.Fld) : g (T p.1 + p.2) * (p.2 ⬝ᵥ b) = (fun p : M.Fld × M.Fld => g p.2 * (b ⬝ᵥ (p.2 - h - D *ᵥ p.1))) (Ψ p) := by
    have h1 : T p.1 + p.2 - h - D *ᵥ p.1 = p.2 := by
      simp only [T]
      abel
    simp only [Ψ, h1, dotProduct_comm b]
  have hm : Measurable fun p : M.Fld × M.Fld => g p.2 * (b ⬝ᵥ (p.2 - h - D *ᵥ p.1)) := by
    have := hg.continuous
    fun_prop
  have i1 : Integrable (fun p : M.Fld × M.Fld => g p.2 * (b ⬝ᵥ (p.2 - h - D *ᵥ p.1))) (M.pairLaw s (.ofReal R) h) := by
    rw [hlaw]
    exact (integrable_map_measure hm.aestronglyMeasurable hΨ.aemeasurable).2 (c1.congr (.of_forall hu))
  have e4 : ∫ p, g (T p.1 + p.2) * (p.2 ⬝ᵥ b) ∂(M.spinLaw (.ofReal R) h).prod (centredGaussian D) = ∫ p, g p.2 * (b ⬝ᵥ (p.2 - h - D *ᵥ p.1)) ∂M.pairLaw s (.ofReal R) h := by
    rw [hlaw, integral_map hΨ.aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall hu)
  rw [e4]
  refine Eq.trans ?_ (MeanDeriv.integral_fieldEtaLaw hM' hb (f := fun p : M.Fld × M.Fld => g p.2 * (b ⬝ᵥ (p.2 - h - D *ᵥ p.1))) i1).symm
  refine integral_congr_ae (.of_forall fun q => ?_)
  have hPq := MeanDeriv.isProbabilityMeasure_spinLaw hM (.ofReal s) q
  have hs2 (y : TorusSite M.N) : Integrable (fun φ : M.Fld => φ y) (M.spinLaw (.ofReal s) q) := (NaturalSize.integrable_spin hM _ q y).integrable one_le_two
  have e5 : M.spinLaw (.ofReal s) q = torusCutLaw M.N M.ε M.g M.lam s q := ObsLaws.cutLawTop_ofReal hs _
  have i2 : Integrable (fun φ : M.Fld => b ⬝ᵥ (D *ᵥ φ)) (M.spinLaw (.ofReal s) q) := by
    simp only [dotProduct, Matrix.mulVec]
    exact integrable_finsetSum _ fun x _ => (integrable_finsetSum _ fun y _ => (hs2 y).const_mul _).const_mul _
  change g q * _ = ∫ φ, g q * (b ⬝ᵥ (q - h - D *ᵥ φ)) ∂torusCutLaw M.N M.ε M.g M.lam s q
  rw [← e5, integral_const_mul]
  congr 1
  simp only [dotProduct_sub b (q - h)]
  rw [integral_sub (integrable_const _) i2, integral_const, probReal_univ, one_smul]
  congr 1
  have e6 (φ : M.Fld) : b ⬝ᵥ (D *ᵥ φ) = ∑ y, (Dᵀ *ᵥ b) y * φ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  simp only [e6]
  rw [integral_finsetSum _ fun y _ => (hs2 y).const_mul _]
  simp only [integral_const_mul]
  rfl

end Phi44Eps.Proofs.LongLengths
