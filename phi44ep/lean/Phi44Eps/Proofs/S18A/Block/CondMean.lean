module

public import Phi44Eps.Defs.S16.Response
public import Phi44Eps.Defs.S18A.StaticCorrelation
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Noise.Mean
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S18A.Diffusion.Prediction

/-!
# The conditional mean of a function of `η` as a function of the observation

Paper `paper/phi44eps.tex`, line 7640: `u(h) = E_{r,h}[F]`, so that `u(h_r) = E_R[F | h_r]`. If `F` has a fourth moment, `u` is of class `C¹`, and it lies in the form domain of the law of `h_r` with its
gradient `∂E_{r,h}[F]` (`exists_condMean`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

variable {M : ObsModel} {r R : ℝ}

private theorem heat_zero (N : ℕ) [NeZero N] : MobilityBounds.heat N 0 = 1 := by
  have h : (fun s : ℝ => Real.exp (-0 * s)) = fun _ => 1 := by
    funext s
    simp
  ext x y
  rw [MobilityBounds.heat, Matrix.circulant_apply, torusHeatKernel, h, LowerKernel.torusLaplaceKernel_one, Matrix.one_apply]
  simp only [sub_eq_zero]

/-- `K_r^{1/2}` is invertible. -/
private theorem smooth_inv (M : ObsModel) (r : ℝ) : MobilityBounds.heat M.N (-(r ^ 2 / 2)) * M.smooth r = 1 := by
  rw [← MobilityBounds.heat_half M r, MobilityBounds.heat_mul, neg_add_cancel, heat_zero]

/-- The mean is of class `C¹`, and its smoothed gradient is square integrable. -/
private theorem mean_facts (hM : M.IsAdmissible) (hr : M.s₀ < r) (hrR : r < R) {F : M.Fld → ℝ} (hF : MemLp F 4 (M.etaLaw (.ofReal R) 0)) :
    ContDiff ℝ 1 (fun k => ∫ η, F η ∂M.etaLaw (.ofReal r) k) ∧ ∀ x, MemLp (fun k => (M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x) 2 (M.obsLaw r (.ofReal R) 0) := by
  have hle : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hrR.le
  have hb := MeanDeriv.isBase_ofReal hM (hr.trans hrR) (0 : M.Fld)
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) 0
  have hF2 : MemLp F 2 (M.etaLaw (.ofReal R) 0) := hF.mono_exponent (by norm_num)
  have hq4 (q : M.Fld) := NoiseLayer.memLp_of_finer hM hr hrR hF q
  have hq (q : M.Fld) := NoiseLayer.memLp_of_finer hM hr hrR hF2 q
  refine ⟨NoiseLayer.contDiff_mean hM hr hq fun q x => NoiseLayer.memLp_eta_mul hM (MeanDeriv.isBase_ofReal hM hr q) (hq4 q) x, fun x => ?_⟩
  have hp2 := MeanDeriv.memLp_comp_snd hF2
  have e1 (k : M.Fld) : ObsVariance.gradVec M r (fun p => F p.2) k = M.smooth r *ᵥ M.meanGrad (.ofReal r) F k := by
    rw [ObsVariance.gradVec, ((meanDerivative M hM r k hr).2.1 F (hq k)).2.2.1]
  have h1 := ObsVariance.aestronglyMeasurable_gradVec hM hb hr hle hp2 x
  have h2 := ObsVariance.integrable_gradVec hM hb hr hle hp2
  simp only [e1] at h1 h2
  refine (memLp_two_iff_integrable_sq h1).2 (h2.mono' (h1.pow 2) (.of_forall fun k => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun x => (M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

/-- The smoothed gradient `K_r^{1/2} ∂E_{r,h}[F]` is square integrable. -/
theorem memLp_smoothGrad (hM : M.IsAdmissible) (hr : M.s₀ < r) (hrR : r < R) {F : M.Fld → ℝ} (hF : MemLp F 4 (M.etaLaw (.ofReal R) 0)) (x : TorusSite M.N) :
    MemLp (fun k => (M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x) 2 (M.obsLaw r (.ofReal R) 0) := (mean_facts hM hr hrR hF).2 x

/-- **The conditional mean is in the form domain** (line 7640). -/
theorem exists_condMean (hM : M.IsAdmissible) (hr : M.s₀ < r) (hrR : r < R) {F : M.Fld → ℝ} (hF : MemLp F 4 (M.etaLaw (.ofReal R) 0)) :
    ∃ (u : Lp ℝ 2 (blockObsLaw M.N M.ε M.g M.lam r R)) (V : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (blockObsLaw M.N M.ε M.g M.lam r R)), InFormDomain (blockObsLaw M.N M.ε M.g M.lam r R) u V ∧
      (∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, u k = ∫ η, F η ∂M.etaLaw (.ofReal r) k) ∧
      ∀ᵐ k ∂blockObsLaw M.N M.ε M.g M.lam r R, (V k).ofLp = M.meanGrad (.ofReal r) F k := by
  have hr0 := hM.s₀_pos.trans hr
  have hR0 := hr0.trans hrR
  have hle : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hrR.le
  have hb := MeanDeriv.isBase_ofReal hM (hr.trans hrR) (0 : M.Fld)
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) 0
  have hPo := ObsVariance.isProbabilityMeasure_obsLaw hM r (.ofReal R) 0
  have hF2 : MemLp F 2 (M.etaLaw (.ofReal R) 0) := hF.mono_exponent (by norm_num)
  let G : M.Fld → ℝ := fun k => ∫ η, F η ∂M.etaLaw (.ofReal r) k
  obtain ⟨hG, hS⟩ : ContDiff ℝ 1 G ∧ ∀ x, MemLp (fun k => (M.smooth r *ᵥ spinGradient G k) x) 2 (M.obsLaw r (.ofReal R) 0) := mean_facts hM hr hrR hF
  -- the mean is square integrable
  have hG2 : MemLp G 2 (M.obsLaw r (.ofReal R) 0) := by
    obtain ⟨κ, hκ, hκe, hmix⟩ := ObsResponse.exists_etaKernel hM hr.le
    rw [hmix (.ofReal R) 0 hb.chain hle] at hF2
    have h1 := ObsVariance.memLp_mean hF2
    simpa only [hκe] using h1
  -- the gradient is square integrable
  have hV (x : TorusSite M.N) : MemLp (fun k => spinGradient G k x) 2 (M.obsLaw r (.ofReal R) 0) := by
    have h1 (k : M.Fld) : spinGradient G k x = ∑ y, MobilityBounds.heat M.N (-(r ^ 2 / 2)) x y * (M.smooth r *ᵥ spinGradient G k) y := by
      have h2 : MobilityBounds.heat M.N (-(r ^ 2 / 2)) *ᵥ (M.smooth r *ᵥ spinGradient G k) = spinGradient G k := by
        rw [Matrix.mulVec_mulVec, smooth_inv, Matrix.one_mulVec]
      exact (congrFun h2 x).symm
    simp only [h1]
    exact memLp_finsetSum _ fun y _ => (hS y).const_mul _
  obtain ⟨-, hU, e, -⟩ := BlockDiffusion.blockEnergy_facts (N := M.N) ⟨hM.ε_nonneg, hM.ε_le⟩ hM.param hr0 hrR
  have hG2' : MemLp G 2 (blockObsLaw M.N M.ε M.g M.lam r R) := hG2
  have hV' : MemLp (fun k => (WithLp.toLp 2 (spinGradient G k) : EuclideanSpace ℝ (TorusSite M.N))) 2 (blockObsLaw M.N M.ε M.g M.lam r R) := MemLp.of_eval_piLp hV
  have key := lipschitzInFormDomain (TorusSite M.N) (BlockDiffusion.blockEnergy M.N M.ε M.g M.lam r R) hU.contDiff hU.isProbabilityMeasure G hG.locallyLipschitz
  rw [← e] at key
  obtain ⟨V, h1, h2⟩ := key hG2' hV'
  exact ⟨hG2'.toLp G, V, h1, hG2'.coeFn_toLp, h2⟩

end Phi44Eps.Proofs.BlockCostProof
