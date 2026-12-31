module

public import Phi44Eps.Statements.S16.Identity
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.TestFunctions
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Response.Transition
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The response decreases if an observation is known

Paper `paper/phi44eps.tex`, Lemma 16.3(iii), line 6205, proof line 6220. The target is `obsOrderFreezing`. A function of the form domain of `(R,h)` is in that of `(ρ,h_ρ)` for almost every `h_ρ`, with the same gradient,
and `Σ_ρ ≤ Σ_R`; this is the statement for the energies. For the response the function `U_b` of the base `(R,h)` plus the constant `E_{R,h}[X_b] - E_{ρ,k}[X_b]` is used in the minimum for the base `(ρ,k)`, so that the
first term is `E_{ρ,k}[Y_b²]`. The response of the base `(ρ,k)` is a measurable function of `k` by `measurable_diffusionResponse`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs

namespace ObsResponse

open ObsForm FormDomain

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- `⟨v, Σ_ρ v⟩ ≤ ⟨v, Σ_R v⟩`. -/
private theorem mobility_form_mono (hM : M.IsAdmissible) {ρ : ℝ} (hρ : M.s₀ < ρ) (hR : .ofReal ρ ≤ R) (v : M.Fld) : v ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ v) ≤ v ⬝ᵥ (M.mobility R *ᵥ v) := by
  have h1 := (Matrix.le_iff.1 (Mobility.mobility_mono hM ((ENNReal.ofReal_lt_ofReal_iff (hM.s₀_pos.trans hρ)).2 hρ) hR)).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1
  exact sub_nonneg.1 h1

private theorem aestronglyMeasurable_gradient (hM : M.IsAdmissible) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient R h F V) : AEStronglyMeasurable V (M.etaLaw R h) := by
  obtain ⟨f, W, -, hW, -⟩ := hF
  have h1 : AEStronglyMeasurable (fun η => M.θ • (W η).ofLp) (M.etaLaw R h) :=
    ((PiLp.continuous_ofLp 2 _).const_smul M.θ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable W)
  refine h1.congr ?_
  filter_upwards [hW] with η h2
  rw [h2]
  change M.θ • M.θ⁻¹ • V η = V η
  rw [smul_smul, mul_inv_cancel₀ (θ_pos hM).ne', one_smul]

/-- **The energy of a function if `h_ρ` is known** (line 6205). -/
theorem energy_freezing (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : M.s₀ < ρ) (hR : .ofReal ρ ≤ R) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient R h F V) :
    (∀ᵐ k ∂M.obsLaw ρ R h, M.HasGradient (.ofReal ρ) k F V) ∧ Integrable (fun k => M.energy (.ofReal ρ) k V V) (M.obsLaw ρ R h) ∧
      ∫ k, M.energy (.ofReal ρ) k V V ∂M.obsLaw ρ R h ≤ M.energy R h V V := by
  obtain ⟨κ, hκ, hκe, hmix⟩ := exists_etaKernel hM hρ.le
  have hmix := hmix R h hb.chain hR
  have hi := (gradientUnique M hM R h hb _ _ _ _ hF hF).2.2.1
  have hle (η : M.Fld) := mobility_form_mono hM hρ hR (V η)
  have h0 (η : M.Fld) : 0 ≤ V η ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ V η) := (mobility_posDef hM (isBase_ofReal hM hρ 0)).posSemidef.dotProduct_mulVec_nonneg (V η)
  have hi' : Integrable (fun η => V η ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ V η)) (M.etaLaw R h) := by
    refine hi.mono' ((by fun_prop : Continuous fun v : M.Fld => v ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ v)).comp_aestronglyMeasurable (aestronglyMeasurable_gradient hM hF)) (.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (h0 η)]
    exact hle η
  have hi'' := hi'
  rw [hmix] at hi''
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hasGradient_iff.1 hF
    rw [hmix] at h1
    filter_upwards [hasFormGradient_of_mixture h1] with k hk
    rw [hκe] at hk
    exact hasGradient_iff.2 hk
  · have h1 := integrable_mean hi''
    simpa only [hκe, ObsModel.energy] using h1
  · have h1 := integral_mean hi''
    simp only [hκe, ← hmix] at h1
    exact h1.trans_le (integral_mono hi' hi hle)

/-- The response of the base `(ρ,k)` is a measurable function of `k`. -/
theorem measurable_response (hM : M.IsAdmissible) {ρ : ℝ} (hρ : M.s₀ < ρ) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) : Measurable fun k => M.response (.ofReal ρ) k κ b b := by
  obtain ⟨ν, hν, hνe, -⟩ := exists_etaKernel hM hρ.le
  have hX : Measurable (M.obs b) := (by unfold ObsModel.obs; fun_prop : Continuous (M.obs b)).measurable
  have hm : Measurable fun k => ∫ η, M.obs b η ∂ν k :=
    (StronglyMeasurable.integral_kernel_prod_right' (f := fun p : M.Fld × M.Fld => M.obs b p.2) (hX.comp measurable_snd).stronglyMeasurable).measurable
  have hf : Measurable (Function.uncurry fun k η => M.obs b η - ∫ η', M.obs b η' ∂ν k) := (hX.comp measurable_snd).sub (hm.comp measurable_fst)
  have hbk (k : M.Fld) := isBase_ofReal hM hρ k
  have hc (k : M.Fld) : (fun η => M.obs b η - ∫ η', M.obs b η' ∂ν k) = M.centred (.ofReal ρ) k b := by
    rw [hνe]
    rfl
  have h1 := measurable_diffusionResponse (M.energyRoot (.ofReal ρ)) hκ (ν := ν) hf fun k => by
    rw [hc, hνe]
    exact memLp_centred hM (memLp_obs hM (hbk k)) b
  convert h1 using 2 with k
  have hP := isProbabilityMeasure_etaLaw hM (.ofReal ρ) k
  rw [hc, hνe, response_eq hM (hbk k), Semigroup.resolventCLM_apply, ← Semigroup.diffusionResponse_eq _ hκ, diffusionResponse, diffusionResponse]
  refine iInf_congr fun F => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [obsClass_coe hM (hbk k) b] with η hη
  rw [hη]

/-- **The response if `h_ρ` is known** (line 6205). -/
theorem response_freezing (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : M.s₀ < ρ) (hR : .ofReal ρ ≤ R) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) :
    Integrable (fun k => M.response (.ofReal ρ) k κ b b) (M.obsLaw ρ R h) ∧ ∫ k, M.response (.ofReal ρ) k κ b b ∂M.obsLaw ρ R h ≤ M.response R h κ b b := by
  obtain ⟨ν, hν, hνe, hmix⟩ := exists_etaKernel hM hρ.le
  have hmix := hmix R h hb.chain hR
  obtain ⟨hU, -, -, -, hΓ, -⟩ := slowPartForm M hM R h hb κ hκ b
  obtain ⟨g1, g2, g3⟩ := energy_freezing hM hb hρ hR hU
  have hY := (memLp_fast hM hb κ b).integrable_sq
  rw [hmix] at hY
  have i1 := integrable_mean hY
  have i2 := integral_mean hY
  simp only [hνe] at i1 i2
  rw [← hmix] at i2
  -- the function `U_b` plus a constant in the minimum for the base `(ρ,k)`
  have hle : ∀ᵐ k ∂M.obsLaw ρ R h, M.response (.ofReal ρ) k κ b b ≤
      ∫ η, M.fast R h κ b η ^ 2 ∂M.etaLaw (.ofReal ρ) k + κ⁻¹ * M.energy (.ofReal ρ) k (M.slowGrad R h κ b) (M.slowGrad R h κ b) := by
    filter_upwards [g1] with k hk
    have hbk := isBase_ofReal hM hρ k
    let c : ℝ := ∫ η, M.obs b η ∂M.etaLaw R h - ∫ η, M.obs b η ∂M.etaLaw (.ofReal ρ) k
    have h1 := (gradientUnique M hM _ k hbk _ _ _ _ hk (hasGradient_const hM hbk c)).2.2.2 1 1
    simp only [one_mul, one_smul, add_zero] at h1
    refine ((slowPartForm M hM _ k hbk κ hκ b).2.2.2.2.2.1 _ _ h1).trans_eq ?_
    congr 1
    refine integral_congr_ae (.of_forall fun η => ?_)
    simp only [ObsModel.fast, ObsModel.centred, c]
    ring
  have hi := i1.add (g2.const_mul κ⁻¹)
  have hint : Integrable (fun k => M.response (.ofReal ρ) k κ b b) (M.obsLaw ρ R h) := by
    refine hi.mono' (measurable_response hM hρ hκ b).aestronglyMeasurable ?_
    filter_upwards [hle] with k hk
    rw [Real.norm_of_nonneg (response_nonneg hM (isBase_ofReal hM hρ k) hκ b)]
    exact hk
  refine ⟨hint, (integral_mono_ae hint hi hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add i1 (g2.const_mul κ⁻¹), integral_const_mul, i2, hΓ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left g3 (inv_pos.2 hκ).le)

end ObsResponse

open ObsResponse

/-- **Lemma 16.3(iii), Order and freezing: the response decreases if an observation is known** (`Phi44Eps.ObsOrder.partFreezing.Stmt`, line 6205). -/
theorem obsOrderFreezing : Phi44Eps.ObsOrder.partFreezing.Stmt := by
  intro M hM R h hR ρ hρ hρR
  have h1 : M.s₀ < ρ := by linarith [hM.s₀_pos]
  exact ⟨fun κ hκ b => response_freezing hM hR.base h1 hρR hκ b, fun F V hF => energy_freezing hM hR.base h1 hρR hF⟩

end Phi44Eps.Proofs
