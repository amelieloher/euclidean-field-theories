module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.WeakGradient
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integration by parts for the law of `η`

Paper `paper/phi44eps.tex`, e.obs.deriv (line 6225), the second formula. The law of `η` has the density `e^{-U}` with `∂U(η) = (θΣ_R)⁻¹(η-h) - m_{s₀}(η)`, and `m_{s₀}(η)` is the mean of the spins given `η`. So
`E[∂F] = E[F(η) ((θΣ_R)⁻¹(η-h) - φ)]` for test functions `F`, and by approximation for `F` in the form domain (`integral_gradient`). The constant function shows that the last factor has the mean zero, so the right side
is `(θΣ_R)⁻¹ cov(η,F) - cov(φ,F)` (`mulVec_cov_eq`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology InnerProductSpace ContDiff

namespace Phi44Eps.Proofs.MeanDeriv

open FormDomain

/-- Convergence in `L²` implies convergence of the integrals against a function in `L²`. -/
private theorem tendsto_integral_mul_L2 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {u : ℕ → Ω → ℝ} {v w : Ω → ℝ} (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (h : Tendsto (fun n => eLpNorm (u n - v) 2 μ) atTop (𝓝 0)) : Tendsto (fun n => ∫ x, u n x * w x ∂μ) atTop (𝓝 (∫ x, v x * w x ∂μ)) := by
  have e {f : Ω → ℝ} (hf : MemLp f 2 μ) : ⟪hw.toLp w, hf.toLp f⟫_ℝ = ∫ x, f x * w x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp, hf.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    rfl
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).2 h
  have h2 := (continuous_const (y := hw.toLp w)).inner (𝕜 := ℝ) continuous_id |>.tendsto (hv.toLp v) |>.comp h1
  rw [← e hv]
  exact h2.congr fun n => e (hu n)

variable {M : ObsModel}

/-! ### Square integrability -/

private theorem expBounded_spin {X : Type} [Fintype X] (x : X) : ExpBounded fun φ : X → ℝ => φ x := by
  refine ⟨1, fun φ => ?_⟩
  have h1 : |φ x| ≤ ∑ y, |φ y| := Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  linarith [Real.add_one_le_exp (1 * ∑ y, |φ y|)]

private theorem memLp_spin (hM : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) (x : TorusSite M.N) : MemLp (fun φ : M.Fld => φ x) 2 (M.spinLaw R h) := by
  refine (memLp_two_iff_integrable_sq (continuous_apply x).aestronglyMeasurable).2 ?_
  simp only [pow_two]
  exact integrable_ferroLaw hM.param.1 _ _ h ((continuous_apply x).mul (continuous_apply x)) (expBounded_mul (expBounded_spin x) (expBounded_spin x))

theorem memLp_fst (hM : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => p.1 x) 2 (M.fieldEtaLaw R h) := by
  have h1 := memLp_spin hM R h x
  rw [← map_fst_fieldEtaLaw hM] at h1
  exact h1.comp_of_map measurable_fst.aemeasurable

private theorem memLp_eta (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (x : TorusSite M.N) : MemLp (fun η : M.Fld => η x) 2 (M.etaLaw R h) := by
  refine (((obsCovariance M hM R h hb).1 (Pi.single x 1) 2 (by simp)).const_mul M.θ).ae_eq (.of_forall fun η => ?_)
  change M.θ * M.obs (Pi.single x 1) η = η x
  rw [ObsModel.obs, single_one_dotProduct, ← mul_assoc, mul_inv_cancel₀ (ObsForm.θ_pos hM).ne', one_mul]

/-- A square integrable function of `η`, as a function of `(φ,η)`. -/
theorem memLp_comp_snd {R : ℝ≥0∞} {h : M.Fld} {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw R h)) : MemLp (fun p : M.Fld × M.Fld => F p.2) 2 (M.fieldEtaLaw R h) := by
  rw [← map_snd_fieldEtaLaw] at hF
  exact hF.comp_of_map measurable_snd.aemeasurable

theorem memLp_snd (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => p.2 x) 2 (M.fieldEtaLaw R h) :=
  memLp_comp_snd (F := fun η => η x) (memLp_eta hM hb x)

/-- The function `((θΣ_R)⁻¹(η-h) - φ)(x)`. -/
private noncomputable def score (M : ObsModel) (R : ℝ≥0∞) (h : M.Fld) (x : TorusSite M.N) (p : M.Fld × M.Fld) : ℝ := ((M.θ • M.mobility R)⁻¹ *ᵥ (p.2 - h)) x - p.1 x

private theorem score_eq (R : ℝ≥0∞) (h : M.Fld) (x : TorusSite M.N) (p : M.Fld × M.Fld) :
    score M R h x p = (∑ y, (M.θ • M.mobility R)⁻¹ x y * p.2 y) - ((M.θ • M.mobility R)⁻¹ *ᵥ h) x - p.1 x := by
  rw [score, Matrix.mulVec_sub, Pi.sub_apply]
  rfl

private theorem memLp_linear (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (x : TorusSite M.N) :
    MemLp (fun p : M.Fld × M.Fld => ∑ y, (M.θ • M.mobility R)⁻¹ x y * p.2 y) 2 (M.fieldEtaLaw R h) :=
  memLp_finsetSum _ fun y _ => (memLp_snd hM hb y).const_mul _

private theorem memLp_score (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (x : TorusSite M.N) : MemLp (score M R h x) 2 (M.fieldEtaLaw R h) := by
  have hP := isProbabilityMeasure_fieldEtaLaw hM R h
  exact (((memLp_linear hM hb x).sub (memLp_const (((M.θ • M.mobility R)⁻¹ *ᵥ h) x))).sub (memLp_fst hM R h x)).ae_eq (.of_forall fun p => (score_eq R h x p).symm)

/-! ### Integration by parts -/

/-- For a law `e^{-U}` and a test function, `∫ ∂ₓF = ∫ F ∂ₓU`. -/
private theorem integral_gibbs {X : Type} [Fintype X] [DecidableEq X] {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 1 U) {F : (X → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (x : X) :
    ∫ k, spinGradient F k x ∂gibbsMeasure U = ∫ k, F k * spinGradient U k x ∂gibbsMeasure U := by
  have hw : ContDiff ℝ 1 fun k => Real.exp (-U k) := hU.neg.exp
  have hd (k : X → ℝ) : fderiv ℝ (fun k => Real.exp (-U k)) k (Pi.single x 1) = -(Real.exp (-U k) * spinGradient U k x) := by
    have h1 := ((hU.differentiable one_ne_zero k).hasFDerivAt.fun_neg.exp).fderiv
    rw [h1, smul_apply, neg_apply, smul_eq_mul, mul_neg]
    rfl
  have hF' : Continuous fun k => fderiv ℝ F k (Pi.single x 1) := (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw' : Continuous fun k => fderiv ℝ (fun k => Real.exp (-U k)) k (Pi.single x 1) := (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure (X → ℝ))) (v := Pi.single x (1 : ℝ)) (f := F) (g := fun k => Real.exp (-U k))
    ((hF'.mul hw.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) _).mul_right) ((hF.continuous.mul hw').integrable_of_hasCompactSupport hc.mul_right)
    ((hF.continuous.mul hw.continuous).integrable_of_hasCompactSupport hc.mul_right) (fun k _ => hF.differentiable one_ne_zero k) fun k _ => hw.differentiable one_ne_zero k
  have e (u : (X → ℝ) → ℝ) : ∫ k, u k ∂gibbsMeasure U = ∫ k, Real.exp (-U k) * u k := by
    rw [gibbsMeasure, integral_withDensity_eq_integral_toReal_smul (by have := hU.continuous; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  simp only [hd, mul_neg, integral_neg, neg_inj] at key
  rw [e, e]
  calc ∫ k, Real.exp (-U k) * spinGradient F k x = ∫ k, fderiv ℝ F k (Pi.single x 1) * Real.exp (-U k) := integral_congr_ae (.of_forall fun k => mul_comm _ _)
    _ = ∫ k, F k * (Real.exp (-U k) * spinGradient U k x) := key.symm
    _ = ∫ k, Real.exp (-U k) * (F k * spinGradient U k x) := integral_congr_ae (.of_forall fun k => by ring)

/-- The formula for a test function. -/
private theorem integral_gradient_test (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (F : SpinTestFunction (TorusSite M.N)) (x : TorusSite M.N) :
    ∫ η, spinGradient F.1 η x ∂M.etaLaw R h = ∫ p, F.1 p.2 * score M R h x p ∂M.fieldEtaLaw R h := by
  obtain ⟨-, -, -, hU, e, hg⟩ := observationEnergy M.N M.ε M.g M.lam R h M.s₀ hM.ε_nonneg hM.ε_le hM.param hb.chain hM.s₀_pos hb.lt
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM R h
  have hF : MemLp F.1 2 (M.etaLaw R h) := (hasFormGradient_testFunction (μ := M.etaLaw R h) F).choose
  have h1 := integral_gibbs (hU.of_le (by simp)) (F.2.1.of_le (by simp)) F.2.2 x
  rw [← e] at h1
  rw [integral_fieldEtaLaw hM hb (f := fun p => F.1 p.2 * score M R h x p) ((memLp_comp_snd hF).integrable_mul (memLp_score hM hb x))]
  refine h1.trans (integral_congr_ae (.of_forall fun η => ?_))
  have hQ : IsProbabilityMeasure (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) := isProbabilityMeasure_ferroLaw hM.param.1 _ _ _
  have hi : Integrable (fun φ : M.Fld => φ x) (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) := integrable_ferroLaw hM.param.1 _ _ η (continuous_apply x) (expBounded_spin x)
  simp only [score]
  rw [integral_const_mul, integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul, (hg η).1, M.θ_smul_mobility (ObsForm.θ_pos hM).ne']
  rfl

/-- **Integration by parts** in the form domain. -/
private theorem integral_gradient (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {F : M.Fld → ℝ} {V : M.Fld → EuclideanSpace ℝ (TorusSite M.N)}
    (hF : HasFormGradient (M.etaLaw R h) F V) (x : TorusSite M.N) : ∫ η, (V η).ofLp x ∂M.etaLaw R h = ∫ p, F p.2 * score M R h x p ∂M.fieldEtaLaw R h := by
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM R h
  obtain ⟨G, hG₁, hG₂⟩ := hF.exists_seq
  obtain ⟨hF₁, hV, -⟩ := hF
  have hm (n : ℕ) : MemLp (G n).1 2 (M.etaLaw R h) := (hasFormGradient_testFunction (μ := M.etaLaw R h) (G n)).choose
  have hm' (n : ℕ) : MemLp (gradE (G n).1) 2 (M.etaLaw R h) := (hasFormGradient_testFunction (μ := M.etaLaw R h) (G n)).choose_spec.choose
  have t1 := tendsto_integral_mul_L2 (fun n => memLp_component (hm' n) x) (memLp_component hV x) (memLp_const (1 : ℝ)) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG₂ (fun _ => zero_le)
    fun n => eLpNorm_mono ((memLp_component (hm' n) x).sub (memLp_component hV x)).aestronglyMeasurable fun η => PiLp.norm_apply_le ((gradE (G n).1 - V) η) x)
  have t2 := tendsto_integral_mul_L2 (fun n => memLp_comp_snd (hm n)) (memLp_comp_snd hF₁) (memLp_score hM hb x) (hG₁.congr fun n => by
    have h1 : AEStronglyMeasurable ((G n).1 - F) ((M.fieldEtaLaw R h).map Prod.snd) := ((hm n).sub hF₁).aestronglyMeasurable
    rw [← map_snd_fieldEtaLaw, eLpNorm_map_measure h1 measurable_snd.aemeasurable]
    rfl)
  simp only [mul_one] at t1
  exact tendsto_nhds_unique t1 (t2.congr fun n => (integral_gradient_test hM hb (G n) x).symm)

/-- **The two formulas for the derivative agree** (line 6225): `(θΣ_R)⁻¹ cov(η,F) = cov(φ,F) + θ⁻¹E[∇F]` for `F` in the form domain. -/
theorem mulVec_cov_eq (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient R h F V) (x : TorusSite M.N) :
    ((M.θ • M.mobility R)⁻¹ *ᵥ fun y => cov[fun p => p.2 y, fun p => F p.2; M.fieldEtaLaw R h]) x =
      cov[fun p => p.1 x, fun p => F p.2; M.fieldEtaLaw R h] + M.θ⁻¹ * ∫ η, V η x ∂M.etaLaw R h := by
  have hP := isProbabilityMeasure_fieldEtaLaw hM R h
  have hP' := ObsForm.isProbabilityMeasure_etaLaw hM R h
  have hF' := ObsForm.hasGradient_iff.1 hF
  have hF2 := memLp_comp_snd hF'.choose
  have h1 := integral_gradient hM hb hF' x
  have h2 : ∫ p, score M R h x p ∂M.fieldEtaLaw R h = 0 := by
    have hz (y : TorusSite M.N) (η : M.Fld) : spinGradient (fun _ : M.Fld => (1 : ℝ)) η y = 0 := by simp [spinGradient]
    have h3 := smoothInFormDomain M hM R h hb (fun _ => 1) contDiff_const (memLp_const 1) fun y => by
      simp only [hz]
      exact memLp_const 0
    have h4 := integral_gradient hM hb (ObsForm.hasGradient_iff.1 h3) x
    simpa [hz] using h4.symm
  have h3 : cov[score M R h x, fun p => F p.2; M.fieldEtaLaw R h] = M.θ⁻¹ * ∫ η, V η x ∂M.etaLaw R h := by
    rw [covariance_eq_sub (memLp_score hM hb x) hF2, h2, zero_mul, sub_zero, ← integral_const_mul]
    exact (integral_congr_ae (.of_forall fun p => mul_comm _ _)).trans h1.symm
  have hL := memLp_linear hM hb x
  have hL' : MemLp (fun p : M.Fld × M.Fld => (∑ y, (M.θ • M.mobility R)⁻¹ x y * p.2 y) - ((M.θ • M.mobility R)⁻¹ *ᵥ h) x) 2 (M.fieldEtaLaw R h) := hL.sub (memLp_const _)
  have h4 : cov[score M R h x, fun p => F p.2; M.fieldEtaLaw R h] =
      ∑ y, (M.θ • M.mobility R)⁻¹ x y * cov[fun p => p.2 y, fun p => F p.2; M.fieldEtaLaw R h] - cov[fun p => p.1 x, fun p => F p.2; M.fieldEtaLaw R h] := by
    have a1 := covariance_fun_sub_left hL' (memLp_fst hM R h x) hF2
    have a2 := covariance_sub_const_left (Y := fun p : M.Fld × M.Fld => F p.2) (hL.integrable one_le_two) (((M.θ • M.mobility R)⁻¹ *ᵥ h) x)
    have a3 := covariance_fun_sum_left (fun y => (memLp_snd hM hb y).const_mul ((M.θ • M.mobility R)⁻¹ x y)) hF2
    simp only [covariance_const_mul_left] at a3
    rw [funext (score_eq R h x)]
    exact a1.trans (congrArg (· - _) (a2.trans a3))
  rw [h4] at h3
  rw [← h3, add_sub_cancel]
  rfl

end Phi44Eps.Proofs.MeanDeriv
