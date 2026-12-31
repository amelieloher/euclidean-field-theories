module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Tilt

/-!
# The derivative of a mean in the observation

Paper `paper/phi44eps.tex`, e.obs.deriv (line 6225). The target is `meanDerivative`. The laws of `(φ,η)` at two observations differ by the weight `exp⟨(θΣ_s)⁻¹k, η⟩`, and those of the spins by the weight `e^{⟨k,φ⟩}`;
so the first formula and the formula for functions of the spins are both the derivative of a mean along exponential weights. The second formula is an integration by parts.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

open MeanDeriv

/-- **The derivative of a mean in the observation** (`Phi44Eps.MeanDerivative.Stmt`, line 6225). -/
theorem meanDerivative : Phi44Eps.MeanDerivative.Stmt := by
  intro M hM s h hs
  have hb (k : M.Fld) : M.IsBase (.ofReal s) k := isBase_ofReal hM hs k
  have hA := (posDef_mobility hM (hb h)).inv
  have hAt : ((M.θ • M.mobility (.ofReal s))⁻¹)ᵀ = (M.θ • M.mobility (.ofReal s))⁻¹ := by simpa using hA.isHermitian.eq
  have hac (k : M.Fld) : M.fieldEtaLaw (.ofReal s) k ≪ M.fieldEtaLaw (.ofReal s) h := by
    have h1 := fieldEtaLaw_add hM (hb h) (hb (h + (k - h)))
    rw [add_sub_cancel] at h1
    exact h1 ▸ tilted_absolutelyContinuous _ _
  have hac' (k : M.Fld) : M.spinLaw (.ofReal s) k ≪ M.spinLaw (.ofReal s) h := by
    have h1 := spinLaw_add hM (.ofReal s) h (k - h)
    rw [add_sub_cancel] at h1
    exact h1 ▸ tilted_absolutelyContinuous _ _
  have key (F : M.Fld × M.Fld → ℝ) (hF : MemLp F 2 (M.fieldEtaLaw (.ofReal s) h)) :
      DifferentiableAt ℝ (fun k => ∫ p, F p ∂M.fieldEtaLaw (.ofReal s) k) h ∧
      M.meanGradPair (.ofReal s) F h = (M.θ • M.mobility (.ofReal s))⁻¹ *ᵥ fun x => cov[fun p => p.2 x, F; M.fieldEtaLaw (.ofReal s) h] := by
    have h1 := differentiableAt_mean (μ := M.fieldEtaLaw (.ofReal s)) (h := h) (isProbabilityMeasure_fieldEtaLaw hM _) ((Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit) (Y := Prod.snd) measurable_snd
      (fun k => fieldEtaLaw_add hM (hb h) (hb (h + k))) hF
    rwa [hAt] at h1
  refine ⟨key, fun F hF => ?_, fun F hF x => ?_⟩
  · have e : (fun k => ∫ η, F η ∂M.etaLaw (.ofReal s) k) = fun k => ∫ p, F p.2 ∂M.fieldEtaLaw (.ofReal s) k := funext fun k => by
      have h1 : AEStronglyMeasurable F ((M.fieldEtaLaw (.ofReal s) k).map Prod.snd) := hF.aestronglyMeasurable.mono_ac ((hac k).map measurable_snd)
      exact integral_map measurable_snd.aemeasurable h1
    have e' : M.meanGradPair (.ofReal s) (fun p => F p.2) h = M.meanGrad (.ofReal s) F h := by rw [ObsModel.meanGrad, e, ObsModel.meanGradPair]
    have hc (x : TorusSite M.N) : cov[fun η => η x, F; M.etaLaw (.ofReal s) h] = cov[fun p => p.2 x, fun p => F p.2; M.fieldEtaLaw (.ofReal s) h] :=
      covariance_map_fun (μ := M.fieldEtaLaw (.ofReal s) h) (Z := Prod.snd) (measurable_pi_apply x).aestronglyMeasurable hF.aestronglyMeasurable measurable_snd.aemeasurable
    obtain ⟨h1, h2⟩ := key (fun p => F p.2) (memLp_comp_snd hF)
    refine ⟨e ▸ h1, ?_, e', fun V hV x => ?_⟩
    · simp only [hc]
      rw [← e', h2]
    · rw [← e', h2]
      exact mulVec_cov_eq hM (hb h) hV x
  · have e : (fun k => ∫ p, F p.1 ∂M.fieldEtaLaw (.ofReal s) k) = fun k => ∫ φ, F φ ∂M.spinLaw (.ofReal s) k := funext fun k => by
      have h1 : AEStronglyMeasurable F ((M.fieldEtaLaw (.ofReal s) k).map Prod.fst) := by
        rw [map_fst_fieldEtaLaw hM]
        exact hF.aestronglyMeasurable.mono_ac (hac' k)
      rw [← map_fst_fieldEtaLaw hM]
      exact (integral_map measurable_fst.aemeasurable h1).symm
    have h1 := (differentiableAt_mean (μ := M.spinLaw (.ofReal s)) (h := h) (isProbabilityMeasure_spinLaw hM _) (A := 1) (by simp) (Y := id) measurable_id (fun k => spinLaw_add hM _ h k) hF).2
    rw [ObsModel.meanGradPair, e, h1, Matrix.transpose_one, Matrix.one_mulVec]
    rfl

end Phi44Eps.Proofs
