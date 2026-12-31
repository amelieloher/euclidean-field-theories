module

public import Phi44Eps.Statements.S16.DiffusionFacts
public import Phi44Eps.Proofs.Foundations.FormDomain.Basic
public import Phi44Eps.Proofs.Foundations.Resolvent.Graph
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.Resolvent.Equation
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.S16.Form.Law
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Gradients in the form domain of the observation

Paper `paper/phi44eps.tex`, line 6144. The targets are `gradientUnique` and `smoothInFormDomain`. A function `F` with the gradient `V = ∇F` is a pair `(F, θ⁻¹ V)` in the form domain of the law of `η`, which has the
density `e^{-U}`. So the gradient is unique, since the form is closable, and a function of class `C¹` in `L²` with its derivatives is in the form domain, since it is locally Lipschitz. The energy
`𝒟_{R,h}(F, F')` is the inner product in `L²` of `B ∂F` and `B ∂F'`, `B = θ Σ_R^{1/2}` (`energy_eq_inner`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs

namespace ObsForm

open FormDomain ResolventForm

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

theorem hasGradient_iff {F : M.Fld → ℝ} {V : M.Fld → M.Fld} :
    M.HasGradient R h F V ↔ HasFormGradient (M.etaLaw R h) F fun η => (WithLp.toLp 2 (M.θ⁻¹ • V η) : EuclideanSpace ℝ (TorusSite M.N)) := by
  constructor
  · rintro ⟨f, W, hf, hW, hfW⟩
    exact (hasFormGradient_coe hfW).congr hf hW
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁.toLp _, h₂.toLp _, h₁.coeFn_toLp, h₂.coeFn_toLp, h₃⟩

/-- The energy is an inner product in `L²`. The integrand is integrable. -/
theorem energy_eq_inner (hM : M.IsAdmissible) (hb : M.IsBase R h) {V V' : M.Fld → M.Fld} {W W' : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (M.etaLaw R h)}
    (hW : W =ᵐ[M.etaLaw R h] fun η => WithLp.toLp 2 (M.θ⁻¹ • V η)) (hW' : W' =ᵐ[M.etaLaw R h] fun η => WithLp.toLp 2 (M.θ⁻¹ • V' η)) :
    Integrable (fun η => V η ⬝ᵥ (M.mobility R *ᵥ V' η)) (M.etaLaw R h) ∧ M.energy R h V V' = ⟪matMul (M.etaLaw R h) (M.energyRoot R) W, matMul (M.etaLaw R h) (M.energyRoot R) W'⟫_ℝ := by
  have hθ := (θ_pos hM).ne'
  have e : (fun η => ⟪matMul (M.etaLaw R h) (M.energyRoot R) W η, matMul (M.etaLaw R h) (M.energyRoot R) W' η⟫_ℝ) =ᵐ[M.etaLaw R h] fun η => V η ⬝ᵥ (M.mobility R *ᵥ V' η) := by
    filter_upwards [coeFn_matMul (M.energyRoot R) W, coeFn_matMul (M.energyRoot R) W', hW, hW'] with η h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (M.energyRoot R *ᵥ (M.θ⁻¹ • V η)) ⬝ᵥ (M.energyRoot R *ᵥ (M.θ⁻¹ • V' η)) = _
    rw [energyRoot_dotProduct hM hb, smul_smul, smul_smul, mul_inv_cancel₀ hθ, one_smul, one_smul]
  exact ⟨(L2.integrable_inner _ _).congr e, by rw [L2.inner_def, ObsModel.energy, integral_congr_ae e]⟩

theorem memLp_centred (hM : M.IsAdmissible) (hc : ∀ b : M.Fld, MemLp (M.obs b) 2 (M.etaLaw R h)) (b : M.Fld) : MemLp (M.centred R h b) 2 (M.etaLaw R h) :=
  have := isProbabilityMeasure_etaLaw hM R h
  (hc b).sub (memLp_const _)

end ObsForm

open ObsForm FormDomain ResolventForm

/-- **The gradient of a function of the form domain is unique** (`Phi44Eps.GradientUnique.Stmt`, line 6144). -/
theorem gradientUnique : Phi44Eps.GradientUnique.Stmt := by
  intro M hM R h hb F F' V V' hF hF'
  obtain ⟨f, W, hf, hW, hfW⟩ := hF
  obtain ⟨f', W', hf', hW', hfW'⟩ := hF'
  have hθ := (θ_pos hM).ne'
  refine ⟨fun hFF => ?_, (Lp.memLp f).ae_eq hf, (energy_eq_inner hM hb hW hW').1, fun c c' => ?_⟩
  · obtain ⟨U, hU, e⟩ := exists_etaLaw_eq_gibbsMeasure hM hb
    have hP := isProbabilityMeasure_etaLaw hM R h
    have h₁ : f - f' = 0 := sub_eq_zero.2 (Lp.ext (hf.trans (hFF.trans hf'.symm)))
    have h₂ : InFormDomain (M.etaLaw R h) (f - f') (W - W') := Submodule.sub_mem _ hfW hfW'
    rw [h₁] at h₂
    have h₃ := (diffusionSemigroupProperties _ 1 U (by simp) hU _ e hP).1 _ h₂
    filter_upwards [hW, hW', (Lp.ext_iff.1 (sub_eq_zero.1 h₃))] with η a₁ a₂ a₃
    rw [a₁, a₂] at a₃
    have a₄ : M.θ⁻¹ • V η = M.θ⁻¹ • V' η := congrArg WithLp.ofLp a₃
    exact smul_right_injective _ (inv_ne_zero hθ) a₄
  · refine ⟨c • f + c' • f', c • W + c' • W', ?_, ?_, Submodule.add_mem _ (Submodule.smul_mem _ c hfW) (Submodule.smul_mem _ c' hfW')⟩
    · filter_upwards [Lp.coeFn_add (c • f) (c' • f'), Lp.coeFn_smul c f, Lp.coeFn_smul c' f', hf, hf'] with η a₁ a₂ a₃ a₄ a₅
      rw [a₁, Pi.add_apply, a₂, a₃, Pi.smul_apply, Pi.smul_apply, a₄, a₅]
      rfl
    · filter_upwards [Lp.coeFn_add (c • W) (c' • W'), Lp.coeFn_smul c W, Lp.coeFn_smul c' W', hW, hW'] with η a₁ a₂ a₃ a₄ a₅
      rw [a₁, Pi.add_apply, a₂, a₃, Pi.smul_apply, Pi.smul_apply, a₄, a₅, smul_add, smul_comm M.θ⁻¹ c, smul_comm M.θ⁻¹ c']
      rfl

/-- **Smooth functions in the form domain** (`Phi44Eps.SmoothInFormDomain.Stmt`, line 6144). -/
theorem smoothInFormDomain : Phi44Eps.SmoothInFormDomain.Stmt := by
  intro M hM R h hb F hF hF₂ hV
  obtain ⟨U, -, e⟩ := exists_etaLaw_eq_gibbsMeasure hM hb
  have hP := isProbabilityMeasure_etaLaw hM R h
  have hac : M.etaLaw R h ≪ volume := e ▸ gibbsMeasure_ac U
  have hG : MemLp (gradE F) 2 (M.etaLaw R h) := by
    refine MemLp.of_eval_piLp fun x => ?_
    exact hV x
  rw [hasGradient_iff]
  refine (hasFormGradient_of_locallyLipschitz hac hF.locallyLipschitz hF₂ hG).congr Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun η => ?_)
  change gradE F η = WithLp.toLp 2 (M.θ⁻¹ • M.θ • spinGradient F η)
  rw [smul_smul, inv_mul_cancel₀ (θ_pos hM).ne', one_smul]
  rfl

end Phi44Eps.Proofs
