module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Order.Rate
import Mathlib.Probability.Moments.Covariance

/-!
# The derivative of a mean as a covariance with an observable, and functions of energy zero

Paper `paper/phi44eps.tex`, lines 6144 and 6250. By e.obs.deriv, `⟨Σ_R v, ∂E_{R,h}[F]⟩ = cov_{R,h}(X_v, F)` (`pairing_eq`). If `F` has the energy zero, then `∂E_{R,h}[F] = 0` (`meanGrad_eq_zero`). The paper
says that such an `F` is constant. Here only the consequence is proved: `E[Y_b F] = κ⁻¹ 𝒟(U_b, F) = 0` for every rate `κ`, so `cov(X_b, F) = E[U_b F]`, and `E[U_b²] ≤ Var(X_b) - Γ_κ[b] → 0` as `κ ↓ 0`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.CostDual

open ObsForm

variable {M : ObsModel}

theorem memLp_of_hasGradient (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient R h F V) :
    MemLp F 2 (M.etaLaw R h) := (gradientUnique M hM R h hb _ _ _ _ hF hF).2.1

theorem energy_nonneg (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (V : M.Fld → M.Fld) : 0 ≤ M.energy R h V V :=
  integral_nonneg fun η => (mobility_posDef hM hb).posSemidef.dotProduct_mulVec_nonneg (V η)

/-- The square of the Cauchy–Schwarz inequality. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := discrim_le_zero (a := ∫ x, f x ^ 2 ∂μ) (b := 2 * ∫ x, f x * g x ∂μ) (c := ∫ x, g x ^ 2 ∂μ) fun t => by
    have h₁ : Integrable (fun x => t * t * f x ^ 2) μ := hf.integrable_sq.const_mul _
    have h₂ : Integrable (fun x => 2 * t * (f x * g x)) μ := (hf.integrable_mul hg).const_mul _
    have h₃ : Integrable (fun x => t * t * f x ^ 2 + 2 * t * (f x * g x)) μ := h₁.add h₂
    have he : ∫ x, (t * f x + g x) ^ 2 ∂μ = t * t * (∫ x, f x ^ 2 ∂μ) + 2 * t * (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂, ← integral_add h₃ hg.integrable_sq]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hp : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    linarith
  rw [discrim] at h
  linarith

/-- `⟨Σ_R v, ∂E_{R,h}[F]⟩ = E[(X_v - E[X_v]) F]` (line 6250). -/
theorem pairing_eq (hM : M.IsAdmissible) {R : ℝ} (hR : M.s₀ < R) (h v : M.Fld) {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw (.ofReal R) h)) :
    (M.mobility (.ofReal R) *ᵥ v) ⬝ᵥ M.meanGrad (.ofReal R) F h = ∫ η, M.centred (.ofReal R) h v η * F η ∂M.etaLaw (.ofReal R) h := by
  have hb := MeanDeriv.isBase_ofReal hM hR h
  have hP := isProbabilityMeasure_etaLaw hM (.ofReal R) h
  have hθ := θ_pos hM
  have hA := (mobility_posDef hM hb).smul hθ
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit
  have hAt : (M.θ • M.mobility (.ofReal R))ᵀ = M.θ • M.mobility (.ofReal R) := by simpa using hA.isHermitian.eq
  have hη (x : TorusSite M.N) : MemLp (fun η : M.Fld => η x) 2 (M.etaLaw (.ofReal R) h) := by
    have h₁ := (memLp_obs hM hb (Pi.single x M.θ))
    have e : M.obs (Pi.single x M.θ) = fun η => η x := funext fun η => by simp [ObsModel.obs, hθ.ne']
    rwa [e] at h₁
  have e₁ : cov[M.obs v, F; M.etaLaw (.ofReal R) h] = M.θ⁻¹ * (v ⬝ᵥ fun x => cov[fun η => η x, F; M.etaLaw (.ofReal R) h]) := by
    have e : M.obs v = fun η => M.θ⁻¹ * ∑ x, v x * η x := rfl
    rw [e, covariance_const_mul_left, covariance_fun_sum_left (fun x => (hη x).const_mul (v x)) hF]
    simp only [covariance_const_mul_left, dotProduct]
  have e₂ : cov[M.obs v, F; M.etaLaw (.ofReal R) h] = ∫ η, M.centred (.ofReal R) h v η * F η ∂M.etaLaw (.ofReal R) h := by
    have hc := memLp_centred hM (memLp_obs hM hb) v
    have h₀ : ∫ η, M.centred (.ofReal R) h v η ∂M.etaLaw (.ofReal R) h = 0 := by
      simp only [ObsModel.centred]
      rw [integral_sub ((memLp_obs hM hb v).integrable one_le_two) (integrable_const _)]
      simp
    have i₁ : Integrable (fun η => M.centred (.ofReal R) h v η * F η) (M.etaLaw (.ofReal R) h) := hc.integrable_mul hF
    calc _ = ∫ η, (M.centred (.ofReal R) h v η * F η - M.centred (.ofReal R) h v η * ∫ η', F η' ∂M.etaLaw (.ofReal R) h) ∂M.etaLaw (.ofReal R) h :=
          integral_congr_ae (Eventually.of_forall fun η => by simp only [ObsModel.centred]; ring)
      _ = _ := by rw [integral_sub i₁ ((hc.integrable one_le_two).mul_const _), integral_mul_const, h₀, zero_mul, sub_zero]
  have e₃ : M.mobility (.ofReal R) *ᵥ v = M.θ⁻¹ • ((M.θ • M.mobility (.ofReal R)) *ᵥ v) := by
    rw [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
  rw [← e₂, e₁, ((meanDerivative M hM R h hR).2.1 F hF).2.1, e₃, smul_dotProduct, smul_eq_mul]
  congr 1
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, dotProduct_comm]

/-- `E[(X_b - E[X_b])²] = Var(X_b)`. -/
theorem integral_centred_sq (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (b : M.Fld) :
    ∫ η, M.centred R h b η ^ 2 ∂M.etaLaw R h = Var[M.obs b; M.etaLaw R h] :=
  (variance_eq_integral (memLp_obs hM hb b).aestronglyMeasurable.aemeasurable).symm

/-- `E[(X_b - E[X_b]) U_b] = E[U_b²] + κ⁻¹ 𝒟(U_b)` and `Var(X_b) = E[(X_b - E[X_b]) U_b] + Γ_κ[b]`. -/
theorem slow_identities (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) :
    ∫ η, M.centred R h b η * M.slow R h κ b η ∂M.etaLaw R h = ∫ η, M.slow R h κ b η ^ 2 ∂M.etaLaw R h + κ⁻¹ * M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) ∧
    Var[M.obs b; M.etaLaw R h] = ∫ η, M.centred R h b η * M.slow R h κ b η ∂M.etaLaw R h + M.response R h κ b b := by
  have hU := memLp_of_hasGradient hM hb (slow_hasGradient hM hb hκ b)
  have hX := memLp_centred hM (memLp_obs hM hb) b
  have hY : MemLp (M.fast R h κ b) 2 (M.etaLaw R h) := hX.sub hU
  have i₁ : Integrable (fun η => M.fast R h κ b η * M.slow R h κ b η) (M.etaLaw R h) := hY.integrable_mul hU
  have i₂ : Integrable (fun η => M.centred R h b η * M.slow R h κ b η) (M.etaLaw R h) := hX.integrable_mul hU
  have i₃ : Integrable (fun η => M.centred R h b η * M.fast R h κ b η) (M.etaLaw R h) := hX.integrable_mul hY
  constructor
  · rw [energy_slowGrad hM hb κ b (slow_hasGradient hM hb hκ b), inv_mul_cancel_left₀ hκ.ne', ← integral_add hU.integrable_sq i₁]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [← M.slow_add_fast R h κ b η]
    ring
  · rw [← integral_centred_sq hM hb, ObsModel.response, ← integral_add i₂ i₃]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [ObsModel.fast]
    ring

/-- A gradient of energy zero vanishes almost everywhere. -/
theorem gradient_eq_zero (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient R h F V) (hV : M.energy R h V V = 0) :
    V =ᵐ[M.etaLaw R h] 0 := by
  have hi := (gradientUnique M hM R h hb _ _ _ _ hF hF).2.2.1
  have h₁ := (integral_eq_zero_iff_of_nonneg (fun η => (mobility_posDef hM hb).posSemidef.dotProduct_mulVec_nonneg (V η)) hi).1 hV
  filter_upwards [h₁] with η h₂
  by_contra hne
  exact ((mobility_posDef hM hb).dotProduct_mulVec_pos hne).ne' h₂

/-- If `𝒟(F) = 0`, then `E[(X_b - E[X_b]) F] = 0`. -/
theorem integral_centred_mul_eq_zero (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient R h F V)
    (hV : M.energy R h V V = 0) (b : M.Fld) : ∫ η, M.centred R h b η * F η ∂M.etaLaw R h = 0 := by
  have hF₂ := memLp_of_hasGradient hM hb hF
  have hX := memLp_centred hM (memLp_obs hM hb) b
  have hV₀ := gradient_eq_zero hM hb hF hV
  have key (κ : ℝ) (hκ : 0 < κ) : (∫ η, M.centred R h b η * F η ∂M.etaLaw R h) ^ 2 ≤ (Var[M.obs b; M.etaLaw R h] - M.response R h κ b b) * ∫ η, F η ^ 2 ∂M.etaLaw R h := by
    have hU := memLp_of_hasGradient hM hb (slow_hasGradient hM hb hκ b)
    have hY : MemLp (M.fast R h κ b) 2 (M.etaLaw R h) := hX.sub hU
    have h₁ : ∫ η, M.fast R h κ b η * F η ∂M.etaLaw R h = 0 := by
      have h₂ := energy_slowGrad hM hb κ b hF
      have h₃ : M.energy R h (M.slowGrad R h κ b) V = 0 := by
        rw [ObsModel.energy, integral_congr_ae (g := fun _ => (0 : ℝ)) (hV₀.mono fun η hη => by simp [hη]), integral_zero]
      exact (mul_eq_zero.1 (h₂.symm.trans h₃)).resolve_left hκ.ne'
    have i₁ : Integrable (fun η => M.slow R h κ b η * F η) (M.etaLaw R h) := hU.integrable_mul hF₂
    have i₂ : Integrable (fun η => M.fast R h κ b η * F η) (M.etaLaw R h) := hY.integrable_mul hF₂
    have h₂ : ∫ η, M.centred R h b η * F η ∂M.etaLaw R h = ∫ η, M.slow R h κ b η * F η ∂M.etaLaw R h := by
      rw [← add_zero (∫ η, M.slow R h κ b η * F η ∂M.etaLaw R h), ← h₁, ← integral_add i₁ i₂]
      exact integral_congr_ae (Eventually.of_forall fun η => by simp only [← M.slow_add_fast R h κ b η]; ring)
    obtain ⟨e₁, e₂⟩ := slow_identities hM hb hκ b
    have h₃ := mul_nonneg (inv_pos.2 hκ).le (energy_nonneg hM hb (M.slowGrad R h κ b))
    rw [h₂]
    exact (sq_integral_mul_le hU hF₂).trans (mul_le_mul_of_nonneg_right (by linarith only [e₁, e₂, h₃]) (integral_nonneg fun η => sq_nonneg _))
  have hlim : Tendsto (fun κ => (Var[M.obs b; M.etaLaw R h] - M.response R h κ b b) * ∫ η, F η ^ 2 ∂M.etaLaw R h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := Var[M.obs b; M.etaLaw R h])).sub (responseRate M hM R h hb b).2).mul_const (∫ η, F η ^ 2 ∂M.etaLaw R h)
  have h₀ := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun κ hκ => key κ hκ)
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₀ (sq_nonneg _))

/-- If `𝒟(F) = 0`, then `∂E_{R,h}[F] = 0`. -/
theorem meanGrad_eq_zero (hM : M.IsAdmissible) {R : ℝ} (hR : M.s₀ < R) {h : M.Fld} {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient (.ofReal R) h F V)
    (hV : M.energy (.ofReal R) h V V = 0) : M.meanGrad (.ofReal R) F h = 0 := by
  have hb := MeanDeriv.isBase_ofReal hM hR h
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (mobility_posDef hM hb).isUnit
  have h₁ := pairing_eq hM hR h ((M.mobility (.ofReal R))⁻¹ *ᵥ M.meanGrad (.ofReal R) F h) (memLp_of_hasGradient hM hb hF)
  rw [integral_centred_mul_eq_zero hM hb hF hV, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h₁
  exact dotProduct_self_eq_zero.1 h₁

end Phi44Eps.Proofs.CostDual
