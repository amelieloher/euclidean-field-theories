module

public import Phi44Eps.Statements.S16.Identity
public import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Phi44Eps.Proofs.Foundations.DiffusionOrder.Main
import Phi44Eps.Proofs.Foundations.FormDomain.Rules
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Resolvent.Graph
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Order.Monotone

/-!
# The signs of the response

Paper `paper/phi44eps.tex`, Lemma 16.3(i), line 6203, proof line 6212. The target is `obsOrderSigns`. The resolvent preserves order, so `U_b` is increasing for `b ≥ 0`, and `∇U_b ≥ 0`. By association
`cov(U_b, F) ≥ 0`. The paper differentiates `cov(e^{t𝓛} X_b, F)` in `t` for a smooth increasing `F`. Here the weak equation `κ E[Y_b ψ] = E[⟨∇U_b, Σ_R ∇ψ⟩]` is used with `ψ = l(l - 𝓛)⁻¹ F`: this function is increasing and
in the form domain, so its gradient is nonnegative and `E[Y_b ψ] ≥ 0`; and `ψ → F` in `L²` for `l → ∞`. No derivative in the time and no smooth approximation are needed.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix InnerProductSpace Topology

namespace Phi44Eps.Proofs

namespace ObsResponse

open ObsForm ResolventForm
open Phi44Eps.Proofs.Semigroup (resolventCLM)

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- The resolvent preserves order (line 6212). -/
theorem resolvent_mono (hM : M.IsAdmissible) (hb : M.IsBase R h) {l : ℝ} (hl : 0 < l) {f : Lp ℝ 2 (M.etaLaw R h)} (hf : AEMonotone (M.etaLaw R h) f) :
    AEMonotone (M.etaLaw R h) (resolventCLM (M.energyRoot R) (M.etaLaw R h) l f) := by
  obtain ⟨-, -, hU, -, hlaw, hk⟩ := Phi44Eps.Proofs.observationEnergy M.N M.ε M.g M.lam R h M.s₀ hM.ε_nonneg hM.ε_le hM.param hb.chain hM.s₀_pos hb.lt
  have e : M.etaLaw R h = gibbsMeasure (Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h) := hlaw
  have hoff (φ : M.Fld) (x y : TorusSite M.N) (hxy : x ≠ y) :
      ((M.energyRoot R)ᵀ * M.energyRoot R * spinHessian (Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h) φ) x y ≤ 0 := by
    have h1 : (M.energyRoot R)ᵀ * M.energyRoot R = M.θ • M.window M.s₀ R := by
      rw [ObsModel.energyRoot, Matrix.transpose_smul, mobilityRoot_transpose, Matrix.smul_mul, Matrix.mul_smul, mobilityRoot_mul_self hM hb, M.θ_smul_mobility (θ_pos hM).ne']
    rw [h1, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (θ_pos hM).le ((hk φ).2.2 x y hxy)
  simp only [Semigroup.resolventCLM_apply]
  revert f
  rw [e]
  rintro f ⟨F, hF, hfF⟩
  have hFm : MemLp F 2 (gibbsMeasure (Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h)) := (Lp.memLp f).ae_eq hfF
  have hfe : hFm.toLp F = f := Lp.ext (hFm.coeFn_toLp.trans hfF.symm)
  obtain ⟨G, hG, hG'⟩ := (diffusionPreservesOrder _ (M.energyRoot R) _ (isUnit_det_energyRoot hM hb) hU hoff F hFm hF).2 l hl
  exact ⟨G, hG, hfe ▸ hG'⟩

/-- An increasing function of the form domain has a nonnegative gradient. -/
theorem gradient_nonneg (hM : M.IsAdmissible) (hb : M.IsBase R h) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hV : M.HasGradient R h F V) (hF : AEMonotone (M.etaLaw R h) F) :
    ∀ᵐ η ∂M.etaLaw R h, 0 ≤ V η := by
  obtain ⟨f, W, hf, hW, hfW⟩ := hV
  obtain ⟨G, hG, hFG⟩ := hF
  obtain ⟨U, hU, e⟩ := exists_etaLaw_eq_gibbsMeasure hM hb
  have hP := isProbabilityMeasure_etaLaw hM R h
  have key : ∀ᵐ η ∂M.etaLaw R h, ∀ x, 0 ≤ (W η).ofLp x := by
    have hfG := hf.trans hFG
    clear hf hW hFG
    revert f W
    rw [e] at hP ⊢
    exact fun f W hfW hfG => (formDomainRules _ U hU hP f W hfW).2.2 G hG hfG
  filter_upwards [key, hW] with η h1 h2 x
  have h3 := h1 x
  rw [h2] at h3
  exact nonneg_of_mul_nonneg_right (a := M.θ⁻¹) h3 (inv_pos.2 (θ_pos hM))

theorem mobility_nonneg (hM : M.IsAdmissible) (hb : M.IsBase R h) (x y : TorusSite M.N) : 0 ≤ M.mobility R x y :=
  mul_nonneg (inv_pos.2 (θ_pos hM)).le (ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos hb.lt x y)

theorem mobility_mulVec_nonneg (hM : M.IsAdmissible) (hb : M.IsBase R h) {v : M.Fld} (hv : 0 ≤ v) : 0 ≤ M.mobility R *ᵥ v :=
  fun x => Finset.sum_nonneg fun y _ => mul_nonneg (mobility_nonneg hM hb x y) (hv y)

/-- `R_l F` is in the form domain. -/
theorem exists_gradient_resolvent (hM : M.IsAdmissible) (hb : M.IsBase R h) {l : ℝ} (hl : 0 < l) (f : Lp ℝ 2 (M.etaLaw R h)) :
    ∃ V, M.HasGradient R h (resolventCLM (M.energyRoot R) (M.etaLaw R h) l f) V := by
  let W := matMul (M.etaLaw R h) (M.energyRoot R)⁻¹ (flux (M.energyRoot R) (M.etaLaw R h) l f)
  refine ⟨fun η => M.θ • (W η).ofLp, _, W, EventuallyEq.rfl, .of_forall fun η => ?_, inFormDomain_of_mem (isUnit_det_energyRoot hM hb) (flux_mem _ hl _)⟩
  change W η = WithLp.toLp 2 (M.θ⁻¹ • M.θ • (W η).ofLp)
  rw [smul_smul, inv_mul_cancel₀ (θ_pos hM).ne', one_smul]

theorem hasGradient_const (hM : M.IsAdmissible) (hb : M.IsBase R h) (c : ℝ) : M.HasGradient R h (fun _ => c) fun _ => 0 := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  have e (η : M.Fld) : spinGradient (fun _ : M.Fld => c) η = 0 := by
    funext x
    simp [spinGradient]
  have h1 := smoothInFormDomain M hM R h hb (fun _ => c) contDiff_const (memLp_const c) fun x => by
    simp only [e]
    exact memLp_const _
  simpa only [e, smul_zero] using h1

/-- `E[Y_b] = 0`. -/
theorem integral_fast (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) : ∫ η, M.fast R h κ b η ∂M.etaLaw R h = 0 := by
  have h1 := energy_slowGrad hM hb κ b (hasGradient_const hM hb 1)
  simp only [ObsModel.energy, Matrix.mulVec_zero, dotProduct_zero, integral_zero, mul_one] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left hκ.ne'

theorem memLp_slow (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b : M.Fld) : MemLp (M.slow R h κ b) 2 (M.etaLaw R h) := Lp.memLp _

theorem memLp_fast (hM : M.IsAdmissible) (hb : M.IsBase R h) (κ : ℝ) (b : M.Fld) : MemLp (M.fast R h κ b) 2 (M.etaLaw R h) :=
  (memLp_centred hM (memLp_obs hM hb) b).sub (memLp_slow R h κ b)

theorem obs_monotone (hM : M.IsAdmissible) {b : M.Fld} (h0 : 0 ≤ b) : Monotone (M.obs b) := fun _ _ hη =>
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hη x) (h0 x)) (inv_pos.2 (θ_pos hM)).le

/-- `U_b` is increasing. -/
theorem slow_mono (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) {b : M.Fld} (h0 : 0 ≤ b) : AEMonotone (M.etaLaw R h) (M.slow R h κ b) :=
  resolvent_mono hM hb hκ ⟨M.centred R h b, fun _ _ hη => sub_le_sub_right (obs_monotone hM h0 hη) _, obsClass_coe hM hb b⟩

/-- `E[Y_b F] ≥ 0` for increasing `F`. -/
theorem integral_fast_mul_nonneg (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) {b : M.Fld} (h0 : 0 ≤ b) {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw R h))
    (hF' : AEMonotone (M.etaLaw R h) F) : 0 ≤ ∫ η, M.fast R h κ b η * F η ∂M.etaLaw R h := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  let f := hF.toLp F
  have hf : AEMonotone (M.etaLaw R h) f := by
    obtain ⟨G, hG, e⟩ := hF'
    exact ⟨G, hG, hF.coeFn_toLp.trans e⟩
  let y := (memLp_fast hM hb κ b).toLp _
  have hy : y =ᵐ[M.etaLaw R h] M.fast R h κ b := MemLp.coeFn_toLp _
  have hU := gradient_nonneg hM hb (slow_hasGradient hM hb hκ b) (slow_mono hM hb hκ h0)
  have key (l : ℝ) (hl : 0 < l) : 0 ≤ ⟪y, resolventCLM (M.energyRoot R) (M.etaLaw R h) l f⟫_ℝ := by
    obtain ⟨V, hV⟩ := exists_gradient_resolvent hM hb hl f
    have hV0 := gradient_nonneg hM hb hV (resolvent_mono hM hb hl hf)
    rw [inner_eq_integral hy EventuallyEq.rfl]
    refine nonneg_of_mul_nonneg_right (a := κ) ?_ hκ
    rw [← energy_slowGrad hM hb κ b hV]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hU, hV0] with η h1 h2
    exact dotProduct_nonneg_of_nonneg h1 (mobility_mulVec_nonneg hM hb h2)
  have hlim := (Semigroup.isResolventFamily_resolventCLM (M.energyRoot R) (μ := M.etaLaw R h)).tendsto_resolvent f
  rw [← inner_eq_integral hy hF.coeFn_toLp]
  exact ge_of_tendsto ((tendsto_const_nhds (x := y)).inner hlim) ((eventually_gt_atTop 0).mono key)

theorem covariance_fast (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw R h)) :
    cov[M.fast R h κ b, F; M.etaLaw R h] = ∫ η, M.fast R h κ b η * F η ∂M.etaLaw R h := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  rw [covariance_eq_sub (memLp_fast hM hb κ b) hF, integral_fast hM hb hκ, zero_mul, sub_zero]
  rfl

/-- `cov(U_b,F) + cov(Y_b,F) = cov(X_b,F)`. -/
theorem covariance_slow_add_fast (hM : M.IsAdmissible) (hb : M.IsBase R h) (κ : ℝ) (b : M.Fld) {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw R h)) :
    cov[M.slow R h κ b, F; M.etaLaw R h] + cov[M.fast R h κ b, F; M.etaLaw R h] = cov[M.obs b, F; M.etaLaw R h] := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  have e : M.slow R h κ b + M.fast R h κ b = M.centred R h b := funext (M.slow_add_fast R h κ b)
  rw [← covariance_add_left (memLp_slow R h κ b) (memLp_fast hM hb κ b) hF, e]
  exact covariance_sub_const_left ((memLp_obs hM hb b).integrable one_le_two) _

/-- The covariances of the slow and of the fast part with an increasing function. -/
theorem covariance_mem_Icc (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) {b : M.Fld} (h0 : 0 ≤ b) {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw R h))
    (hF' : AEMonotone (M.etaLaw R h) F) :
    cov[M.slow R h κ b, F; M.etaLaw R h] ∈ Set.Icc 0 (cov[M.obs b, F; M.etaLaw R h]) ∧ cov[M.fast R h κ b, F; M.etaLaw R h] ∈ Set.Icc 0 (cov[M.obs b, F; M.etaLaw R h]) := by
  have h1 : 0 ≤ cov[M.slow R h κ b, F; M.etaLaw R h] := obsAssociation M hM R h hb M.s₀ le_rfl hb.lt _ _ (memLp_slow R h κ b) hF (slow_mono hM hb hκ h0) hF'
  have h2 : 0 ≤ cov[M.fast R h κ b, F; M.etaLaw R h] := by
    rw [covariance_fast hM hb hκ b hF]
    exact integral_fast_mul_nonneg hM hb hκ h0 hF hF'
  have h3 := covariance_slow_add_fast hM hb κ b hF
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

end ObsResponse

open ObsResponse ObsForm

/-- **Lemma 16.3(i), Order and freezing: signs** (`Phi44Eps.ObsOrder.partSigns.Stmt`, line 6203). -/
theorem obsOrderSigns : Phi44Eps.ObsOrder.partSigns.Stmt := by
  intro M hM R h hR κ hκ
  have hb := hR.base
  have hP := isProbabilityMeasure_etaLaw hM R h
  refine ⟨fun b h0 => ⟨slow_mono hM hb hκ h0, ?_, fun F hF hF' => covariance_mem_Icc hM hb hκ h0 hF hF'⟩, fun x y => ?_⟩
  · filter_upwards [gradient_nonneg hM hb (slow_hasGradient hM hb hκ b) (slow_mono hM hb hκ h0)] with η h1
    exact ⟨h1, mobility_mulVec_nonneg hM hb h1⟩
  · have hs (x : TorusSite M.N) : (0 : M.Fld) ≤ Pi.single x 1 := Pi.single_nonneg.2 zero_le_one
    have hX := memLp_obs hM hb (Pi.single x 1)
    have h1 := (covariance_mem_Icc hM hb hκ (hs y) hX ⟨_, obs_monotone hM (hs x), EventuallyEq.rfl⟩).2
    have e : M.responseMat R h κ x y = cov[M.fast R h κ (Pi.single y 1), M.obs (Pi.single x 1); M.etaLaw R h] := by
      rw [← covariance_sub_const_right (hX.integrable one_le_two) (∫ η', M.obs (Pi.single x 1) η' ∂M.etaLaw R h)]
      refine Eq.trans ?_ (covariance_fast hM hb hκ (Pi.single y 1) (memLp_centred hM (memLp_obs hM hb) (Pi.single x 1))).symm
      exact integral_congr_ae (.of_forall fun η => mul_comm _ _)
    rw [e, covariance_comm (M.obs (Pi.single x 1))]
    exact h1

end Phi44Eps.Proofs
