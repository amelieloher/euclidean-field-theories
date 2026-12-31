module

public import Phi44Eps.Statements.S16.DiffusionFacts
public import Phi44Eps.Proofs.Foundations.Resolvent.Graph
public import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Phi44Eps.Proofs.Foundations.Resolvent.Equation
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Covariance

/-!
# Slow part, response and energy

Paper `paper/phi44eps.tex`, lines 6152–6178 (e.obs.pair, e.obs.var, e.obs.energy). The targets are `slowPartForm` and `responseBilinear`. Let `f_b ∈ L²` be the class of `X_b - E[X_b]` and `S` the resolvent
`κ(κ - 𝓛)⁻¹`. Then `Γ_κ(v,b) = ⟨f_v, f_b - S f_b⟩`, and the weak equation `⟨B ∂(S f), B ∂w⟩ = κ⟨f - S f, w⟩` for `w` in the form domain gives all identities. The minimum is the expansion of the square at `U_b`. The
response is linear in both arguments since `b ↦ f_b` and `S` are linear, and symmetric since `S` is.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs

namespace ObsForm

open FormDomain ResolventForm
open Phi44Eps.Proofs.Semigroup (resolventCLM)

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- The class of `X_b - E[X_b]` in `L²`. -/
@[expose] noncomputable def obsClass (M : ObsModel) (R : ℝ≥0∞) (h b : M.Fld) : Lp ℝ 2 (M.etaLaw R h) := toL2 (M.etaLaw R h) (M.centred R h b)

theorem memLp_obs (hM : M.IsAdmissible) (hb : M.IsBase R h) (b : M.Fld) : MemLp (M.obs b) 2 (M.etaLaw R h) := (obsCovariance M hM R h hb).1 b 2 (by simp)

theorem obsClass_coe (hM : M.IsAdmissible) (hb : M.IsBase R h) (b : M.Fld) : obsClass M R h b =ᵐ[M.etaLaw R h] M.centred R h b := by
  have hc := memLp_centred hM (memLp_obs hM hb) b
  rw [obsClass, toL2, dite_eq_left hc]
  exact hc.coeFn_toLp

theorem slow_coe (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b : M.Fld) : ⇑(resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b)) = M.slow R h κ b := rfl

theorem fast_coe (hM : M.IsAdmissible) (hb : M.IsBase R h) (κ : ℝ) (b : M.Fld) :
    ⇑(obsClass M R h b - resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b)) =ᵐ[M.etaLaw R h] M.fast R h κ b := by
  filter_upwards [Lp.coeFn_sub (obsClass M R h b) (resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b)), obsClass_coe hM hb b] with η h₁ h₂
  rw [h₁, Pi.sub_apply, h₂, slow_coe]
  rfl

theorem inner_eq_integral {μ : Measure M.Fld} {f g : Lp ℝ 2 μ} {F G : M.Fld → ℝ} (hf : f =ᵐ[μ] F) (hg : g =ᵐ[μ] G) : ⟪f, g⟫_ℝ = ∫ η, F η * G η ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with η h₁ h₂
  rw [h₁, h₂]
  exact mul_comm _ _

theorem response_eq (hM : M.IsAdmissible) (hb : M.IsBase R h) (κ : ℝ) (v b : M.Fld) :
    M.response R h κ v b = ⟪obsClass M R h v, obsClass M R h b - resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b)⟫_ℝ :=
  (inner_eq_integral (obsClass_coe hM hb v) (fast_coe hM hb κ b)).symm

/-- `θ⁻¹ ∇U_b = B⁻¹ (B ∂U_b)`, read off from the projection. -/
theorem slowGrad_coe (hM : M.IsAdmissible) (hb : M.IsBase R h) (κ : ℝ) (b : M.Fld) :
    matMul (M.etaLaw R h) (M.energyRoot R)⁻¹ (flux (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b)) =ᵐ[M.etaLaw R h] fun η => WithLp.toLp 2 (M.θ⁻¹ • M.slowGrad R h κ b η) := by
  have hθ := (θ_pos hM).ne'
  have hu := isUnit_det_mobilityRoot hM hb
  have hB : (M.energyRoot R)⁻¹ = M.θ⁻¹ • (M.mobilityRoot R)⁻¹ := Matrix.inv_eq_right_inv (by
    rw [ObsModel.energyRoot, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hθ, one_smul, Matrix.mul_nonsing_inv _ hu])
  filter_upwards [coeFn_matMul (M.energyRoot R)⁻¹ (flux (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b)), Lp.coeFn_smul (√κ) (M.slowPair R h κ b).snd] with η h₁ h₂
  have h₃ : flux (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b) η = √κ • (M.slowPair R h κ b).snd η := h₂
  rw [h₁, h₃, hB]
  change WithLp.toLp 2 ((M.θ⁻¹ • (M.mobilityRoot R)⁻¹) *ᵥ (√κ • ((M.slowPair R h κ b).snd η).ofLp)) = WithLp.toLp 2 (M.θ⁻¹ • √κ • ((M.mobilityRoot R)⁻¹ *ᵥ ((M.slowPair R h κ b).snd η).ofLp))
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul]

theorem slow_inFormDomain (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) :
    InFormDomain (M.etaLaw R h) (resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b))
      (matMul (M.etaLaw R h) (M.energyRoot R)⁻¹ (flux (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b))) :=
  inFormDomain_of_mem (isUnit_det_energyRoot hM hb) (flux_mem _ hκ _)

theorem slow_hasGradient (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) : M.HasGradient R h (M.slow R h κ b) (M.slowGrad R h κ b) :=
  ⟨_, _, Filter.EventuallyEq.rfl, slowGrad_coe hM hb κ b, slow_inFormDomain hM hb hκ b⟩

/-- `∇X_b = b`. -/
theorem centred_hasGradient (hM : M.IsAdmissible) (hb : M.IsBase R h) (b : M.Fld) : M.HasGradient R h (M.centred R h b) fun _ => b := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  have hθ := (θ_pos hM).ne'
  have hd (η : M.Fld) : spinGradient (M.centred R h b) η = M.θ⁻¹ • b := by
    have h₁ : HasFDerivAt (fun η : M.Fld => ∑ x, b x * η x) (∑ x, b x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite M.N => ℝ) x) η :=
      HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_apply x η).const_mul (b x)
    have h₂ : HasFDerivAt (M.centred R h b) (M.θ⁻¹ • ∑ x, b x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite M.N => ℝ) x) η := (h₁.const_mul M.θ⁻¹).sub_const _
    funext y
    rw [spinGradient, h₂.fderiv]
    simp [Pi.single_apply]
  have hC : ContDiff ℝ 1 (M.centred R h b) := by
    unfold ObsModel.centred ObsModel.obs dotProduct
    fun_prop
  have h₃ := smoothInFormDomain M hM R h hb _ hC (memLp_centred hM (memLp_obs hM hb) b) fun x => by
    simp only [hd]
    exact memLp_const _
  simpa only [hd, smul_smul, mul_inv_cancel₀ hθ, one_smul] using h₃

/-- The weak equation of the slow part: `𝒟(U_b, ψ) = κ E[Y_b ψ]` (e.obs.pair). -/
theorem energy_slowGrad (hM : M.IsAdmissible) (hb : M.IsBase R h) (κ : ℝ) (b : M.Fld) {ψ : M.Fld → ℝ} {V : M.Fld → M.Fld} (hψ : M.HasGradient R h ψ V) :
    M.energy R h (M.slowGrad R h κ b) V = κ * ∫ η, M.fast R h κ b η * ψ η ∂M.etaLaw R h := by
  obtain ⟨f, W, hf, hW, hfW⟩ := hψ
  rw [(energy_eq_inner hM hb (slowGrad_coe hM hb κ b) hW).2, matMul_inv (isUnit_det_energyRoot hM hb), flux_inner _ _ (mem_of_inFormDomain _ hfW),
    inner_eq_integral (fast_coe hM hb κ b) hf]

theorem energy_comm (hM : M.IsAdmissible) (hb : M.IsBase R h) (V W : M.Fld → M.Fld) : M.energy R h V W = M.energy R h W V :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => mobility_symm hM hb _ _)

end ObsForm

open ObsForm FormDomain ResolventForm

/-- **Slow part, response and energy** (`Phi44Eps.SlowPartForm.Stmt`, lines 6163–6178). -/
theorem slowPartForm : Phi44Eps.SlowPartForm.Stmt := by
  intro M hM R h hb κ hκ b
  have hU := slow_hasGradient hM hb hκ b
  have hX (v : M.Fld) := centred_hasGradient hM hb v
  have hpair (v : M.Fld) : κ * M.response R h κ v b = M.energy R h (fun _ => v) (M.slowGrad R h κ b) := by
    rw [energy_comm hM hb, energy_slowGrad hM hb κ b (hX v), ObsModel.response]
    simp only [mul_comm (M.centred R h v _)]
  -- the square integrable functions
  have hY : MemLp (M.fast R h κ b) 2 (M.etaLaw R h) := (Lp.memLp _).ae_eq (fast_coe hM hb κ b)
  have hUm : MemLp (M.slow R h κ b) 2 (M.etaLaw R h) := (gradientUnique M hM R h hb _ _ _ _ hU hU).2.1
  have hE := (gradientUnique M hM R h hb _ _ _ _ hU hU).2.2.1
  have hE₀ {V : M.Fld → M.Fld} : 0 ≤ M.energy R h V V := integral_nonneg fun η => (mobility_posDef hM hb).posSemidef.dotProduct_mulVec_nonneg (V η)
  have hUU := energy_slowGrad hM hb κ b hU
  have hΓ : M.response R h κ b b = ∫ η, M.fast R h κ b η ^ 2 ∂M.etaLaw R h + κ⁻¹ * M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) := by
    have i : Integrable (fun η => M.fast R h κ b η * M.slow R h κ b η) (M.etaLaw R h) := hY.integrable_mul hUm
    rw [hUU, inv_mul_cancel_left₀ hκ.ne', ← integral_add hY.integrable_sq i, ObsModel.response]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    simp only [← M.slow_add_fast R h κ b η]
    ring
  refine ⟨hU, hX b, fun ψ V hψ => energy_slowGrad hM hb κ b hψ, fun v => ⟨hpair v, hpair v⟩, hΓ, fun ψ V hψ => ?_, ?_, ?_, ?_⟩
  · -- the expansion of the square at `U_b`
    obtain ⟨-, -, hVi, -⟩ := gradientUnique M hM R h hb _ _ _ _ hψ hψ
    have hD : M.HasGradient R h (fun η => 1 * ψ η + (-1) * M.slow R h κ b η) fun η => (1 : ℝ) • V η + (-1 : ℝ) • M.slowGrad R h κ b η := (gradientUnique M hM R h hb _ _ _ _ hψ hU).2.2.2 1 (-1)
    have hDm : MemLp (fun η => 1 * ψ η + (-1) * M.slow R h κ b η) 2 (M.etaLaw R h) := (gradientUnique M hM R h hb _ _ _ _ hD hD).2.1
    have hcross := energy_slowGrad hM hb κ b hD
    have hUV := (gradientUnique M hM R h hb _ _ _ _ hU hψ).2.2.1
    -- the square of the function
    have e₁ : ∫ η, (M.centred R h b η - ψ η) ^ 2 ∂M.etaLaw R h = ∫ η, M.fast R h κ b η ^ 2 ∂M.etaLaw R h -
        2 * ∫ η, M.fast R h κ b η * (1 * ψ η + (-1) * M.slow R h κ b η) ∂M.etaLaw R h + ∫ η, (1 * ψ η + (-1) * M.slow R h κ b η) ^ 2 ∂M.etaLaw R h := by
      have i₂ : Integrable (fun η => 2 * (M.fast R h κ b η * (1 * ψ η + (-1) * M.slow R h κ b η))) (M.etaLaw R h) := (hY.integrable_mul hDm).const_mul 2
      have i₃ : Integrable (fun η => M.fast R h κ b η ^ 2 - 2 * (M.fast R h κ b η * (1 * ψ η + (-1) * M.slow R h κ b η))) (M.etaLaw R h) := hY.integrable_sq.sub i₂
      rw [← integral_const_mul, ← integral_sub hY.integrable_sq i₂, ← integral_add i₃ hDm.integrable_sq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simp only [← M.slow_add_fast R h κ b η]
      ring
    -- the energy of the difference
    have e₂ : M.energy R h (M.slowGrad R h κ b) (fun η => (1 : ℝ) • V η + (-1 : ℝ) • M.slowGrad R h κ b η) =
        M.energy R h (M.slowGrad R h κ b) V - M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) := by
      simp only [ObsModel.energy]
      rw [← integral_sub hUV hE]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simp only [one_smul, neg_smul, Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg]
      ring
    have e₃ : M.energy R h (fun η => (1 : ℝ) • V η + (-1 : ℝ) • M.slowGrad R h κ b η) (fun η => (1 : ℝ) • V η + (-1 : ℝ) • M.slowGrad R h κ b η) =
        M.energy R h V V - 2 * M.energy R h (M.slowGrad R h κ b) V + M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) := by
      simp only [ObsModel.energy]
      have i₃ : Integrable (fun η => V η ⬝ᵥ (M.mobility R *ᵥ V η) - 2 * (M.slowGrad R h κ b η ⬝ᵥ (M.mobility R *ᵥ V η))) (M.etaLaw R h) := hVi.sub (hUV.const_mul 2)
      rw [← integral_const_mul, ← integral_sub hVi (hUV.const_mul 2), ← integral_add i₃ hE]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simp only [one_smul, neg_smul, Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg, add_dotProduct, neg_dotProduct, mobility_symm hM hb (V η) (M.slowGrad R h κ b η)]
      ring
    have n₁ : 0 ≤ ∫ η, (1 * ψ η + (-1) * M.slow R h κ b η) ^ 2 ∂M.etaLaw R h := integral_nonneg fun η => sq_nonneg _
    have n₂ : 0 ≤ κ⁻¹ * M.energy R h (fun η => (1 : ℝ) • V η + (-1 : ℝ) • M.slowGrad R h κ b η) (fun η => (1 : ℝ) • V η + (-1 : ℝ) • M.slowGrad R h κ b η) := mul_nonneg (inv_pos.2 hκ).le hE₀
    have e₄ : ∫ η, M.fast R h κ b η * (1 * ψ η + (-1) * M.slow R h κ b η) ∂M.etaLaw R h =
        κ⁻¹ * (M.energy R h (M.slowGrad R h κ b) V - M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b)) := by
      rw [← e₂, hcross, inv_mul_cancel_left₀ hκ.ne']
    rw [e₃] at n₂
    rw [hΓ, e₁, e₄]
    linarith only [n₁, n₂]
  · refine hE.mono' ?_ (Filter.Eventually.of_forall fun η => ?_)
    · have hm : AEStronglyMeasurable (M.slowGrad R h κ b) (M.etaLaw R h) := by
        unfold ObsModel.slowGrad
        have h₁ : AEStronglyMeasurable (fun η => ((M.slowPair R h κ b).snd η).ofLp) (M.etaLaw R h) := (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
        exact ((by fun_prop : Continuous fun v : M.Fld => √κ • ((M.mobilityRoot R)⁻¹ *ᵥ v))).comp_aestronglyMeasurable h₁
      exact (by unfold sqNorm; fun_prop : Continuous fun v : M.Fld => sqNorm (M.mobility R *ᵥ v)).comp_aestronglyMeasurable hm
    · have n : 0 ≤ sqNorm (M.flux R h κ b η) := Finset.sum_nonneg fun x _ => sq_nonneg _
      rw [Real.norm_of_nonneg n]
      exact sqNorm_mobility_le hM hb _
  · exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun η => Finset.sum_nonneg fun x _ => sq_nonneg _) hE (Filter.Eventually.of_forall fun η => sqNorm_mobility_le hM hb _)
  · have h₁ : 0 ≤ κ * ∫ η, M.fast R h κ b η ^ 2 ∂M.etaLaw R h := mul_nonneg hκ.le (integral_nonneg fun η => sq_nonneg _)
    rw [hΓ, mul_add, mul_inv_cancel_left₀ hκ.ne']
    linarith only [h₁]

end Phi44Eps.Proofs
