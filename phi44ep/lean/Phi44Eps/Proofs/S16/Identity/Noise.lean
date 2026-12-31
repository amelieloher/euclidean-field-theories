module

public import Phi44Eps.Statements.S16.Facts
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Tower

/-!
# The noise in the observation `h_ρ`

Paper `paper/phi44eps.tex`, e.obs.hatzeta (line 6305) and the second factor in e.obs.bessel (line 6373). By e.obs.backward the pair `(h_ρ,η)` is `(h + D_{ρ,R}D_{s₀,R}⁻¹(η-h) + ζ, η)` with a Gaussian field `ζ` that is
independent of `η` (`compProd_eq`). So for a vector field `V` of `η` the function `⟨ζ̂, V⟩` is square integrable, and `E_{R,h}[⟨ζ̂,V⟩²] = E_{R,h}[⟨V, cov(ζ̂) V⟩] ≤ 2 d_ρ 𝒟_{R,h}(V)` (`memLp_hatNoise`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.TwoScale

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- `E[⟨a,ζ⟩²] = ⟨a, S a⟩`. -/
private theorem integral_dotProduct_sq {X : Type} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (a : X → ℝ) : ∫ z, (a ⬝ᵥ z) ^ 2 ∂centredGaussian S = a ⬝ᵥ (S *ᵥ a) := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  let L : (X → ℝ) →L[ℝ] ℝ := ∑ x, a x • ContinuousLinearMap.proj x
  have hL : (L : (X → ℝ) → ℝ) = fun z => a ⬝ᵥ z := by
    funext z
    simp [L, dotProduct]
  have hd (z : X → ℝ) : (S *ᵥ a) ⬝ᵥ spinGradient (fun z => a ⬝ᵥ z) z = a ⬝ᵥ (S *ᵥ a) := by
    rw [GaussianParts.dotProduct_spinGradient, ← hL, L.fderiv, hL]
  have h := (gaussianByParts X S a (fun z => a ⬝ᵥ z) hS (hL ▸ L.contDiff) (GaussianParts.memLp_dotProduct S a) (by simp only [hd]; exact memLp_const _)).2
  simp only [hd, integral_const, probReal_univ, one_smul] at h
  simpa only [sq] using h

/-- The covariance of the noise `ζ_{ρ|s₀}` (line 5994). -/
@[expose] noncomputable def noiseCov (M : ObsModel) (ρ : ℝ) (R : ℝ≥0∞) : M.Mat := M.window ρ R * (1 - M.window ρ R * (M.window M.s₀ R)⁻¹)

/-- The law of `(h_ρ, η)` as an image of the product of the law of `η` and the law of the noise. -/
private theorem compProd_eq (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : M.s₀ < ρ) (hρR : .ofReal ρ < R) {ν : Kernel M.Fld M.Fld} [IsMarkovKernel ν]
    (hν : ∀ k, ν k = M.etaLaw (.ofReal ρ) k) :
    M.obsLaw ρ R h ⊗ₘ ν = ((M.etaLaw R h).prod (centredGaussian (noiseCov M ρ R))).map fun p => (h + (M.window ρ R * (M.window M.s₀ R)⁻¹) *ᵥ (p.1 - h) + p.2, p.1) := by
  have h0 := hM.s₀_pos
  have hP : IsProbabilityMeasure (M.obsLaw ρ R h) := ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 ρ R h
  have hP' : IsProbabilityMeasure (M.pairLaw M.s₀ R h) := ObsLaws.isProbabilityMeasure_pairLaw hM.param.1 M.s₀ R h
  have hG := ObsEnergy.isGaussian_centredGaussian (noiseCov M ρ R)
  have key := ((backwardObservation M hM R h hb.chain).1 M.s₀ ρ h0 hρ hρR.le).2.2
  have hm : Measurable fun k : M.Fld => (M.pairLaw M.s₀ (.ofReal ρ) k).map fun q => (k, q) := ObsLaws.measurable_pairLaw_mk hM.param.1 M.s₀ (h0.trans hρ)
  let π : M.Fld × (M.Fld × M.Fld) → M.Fld × M.Fld := fun p => (p.1, p.2.2)
  have hπ : Measurable π := by fun_prop
  have e1 : M.obsLaw ρ R h ⊗ₘ ν = ((M.obsLaw ρ R h).bind fun k => (M.pairLaw M.s₀ (.ofReal ρ) k).map fun q => (k, q)).map π := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_compProd hf, lintegral_map hf hπ, Measure.lintegral_bind (f := fun p => f (π p)) hm.aemeasurable (hf.comp hπ).aemeasurable]
    refine lintegral_congr fun k => ?_
    have hk : Measurable fun q : M.Fld × M.Fld => (k, q) := by fun_prop
    rw [lintegral_map (f := fun p => f (π p)) (hf.comp hπ) hk, hν]
    change ∫⁻ η, f (k, η) ∂(M.pairLaw M.s₀ (.ofReal ρ) k).map Prod.snd = _
    rw [lintegral_map (f := fun η => f (k, η)) (hf.comp (measurable_const.prodMk measurable_id)) measurable_snd]
  rw [e1, key, Measure.map_map hπ (by fun_prop)]
  have e2 : M.etaLaw R h = (M.pairLaw M.s₀ R h).map Prod.snd := rfl
  have e3 : ((M.pairLaw M.s₀ R h).map Prod.snd).prod (centredGaussian (noiseCov M ρ R)) = ((M.pairLaw M.s₀ R h).prod (centredGaussian (noiseCov M ρ R))).map (Prod.map Prod.snd id) := by
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
  rw [e2, e3, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **The noise is square integrable against a vector field of `η`** (lines 6305 and 6373). -/
theorem memLp_hatNoise (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : 2 * M.s₀ ≤ ρ) (hρR : .ofReal ρ < R) {ν : Kernel M.Fld M.Fld} [IsMarkovKernel ν]
    (hν : ∀ k, ν k = M.etaLaw (.ofReal ρ) k) {V : M.Fld → M.Fld} (hV : Measurable V) (hV₂ : ∀ x, MemLp (fun η => V η x) 2 (M.etaLaw R h)) :
    MemLp (fun p : M.Fld × M.Fld => M.hatNoise ρ R h p.1 p.2 ⬝ᵥ V p.2) 2 (M.obsLaw ρ R h ⊗ₘ ν) ∧
      ∫ p, (M.hatNoise ρ R h p.1 p.2 ⬝ᵥ V p.2) ^ 2 ∂(M.obsLaw ρ R h ⊗ₘ ν) ≤ 2 * M.d ρ * M.energy R h V V := by
  have h0 := hM.s₀_pos
  have hρ' : M.s₀ < ρ := by linarith
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM R h
  have hG := ObsEnergy.isGaussian_centredGaussian (noiseCov M ρ R)
  have hC : (noiseCov M ρ R).PosSemidef := ((backwardObservation M hM R h hb.chain).1 M.s₀ ρ h0 hρ' hρR.le).2.1
  obtain ⟨hcov, hle⟩ := (backwardObservation M hM R h hb.chain).2 ρ hρ hρR
  set A : M.Mat := M.mobility R * (M.mobility (.ofReal ρ))⁻¹ with hA
  let Z (p : M.Fld × M.Fld) : ℝ := M.hatNoise ρ R h p.1 p.2 ⬝ᵥ V p.2
  let Ψ (p : M.Fld × M.Fld) : M.Fld × M.Fld := (h + (M.window ρ R * (M.window M.s₀ R)⁻¹) *ᵥ (p.1 - h) + p.2, p.1)
  have hΨ : Measurable Ψ := by fun_prop
  have hZ : Measurable Z := by
    simp only [Z, ObsModel.hatNoise, ObsModel.noise, dotProduct]
    refine Finset.measurable_sum _ fun x _ => Measurable.mul ?_ ((measurable_pi_apply x).comp (hV.comp measurable_snd))
    fun_prop
  have hZΨ (p : M.Fld × M.Fld) : Z (Ψ p) = (A *ᵥ p.2) ⬝ᵥ V p.1 := by
    simp only [Z, Ψ, ObsModel.hatNoise, ObsModel.noise]
    congr 2
    abel
  have hmem : MemLp (fun p : M.Fld × M.Fld => (A *ᵥ p.2) ⬝ᵥ V p.1) 2 ((M.etaLaw R h).prod (centredGaussian (noiseCov M ρ R))) := by
    refine memLp_finsetSum _ fun x _ => ?_
    refine (memLp_mul_prod (hV₂ x) (GaussianParts.memLp_dotProduct (noiseCov M ρ R) (A x))).ae_eq (.of_forall fun p => ?_)
    exact mul_comm _ _
  have hlaw := compProd_eq hM hb hρ' hρR hν
  rw [hlaw]
  refine ⟨(memLp_map_measure_iff hZ.aestronglyMeasurable hΨ.aemeasurable).2 (hmem.ae_eq (.of_forall fun p => (hZΨ p).symm)), ?_⟩
  rw [integral_map hΨ.aemeasurable (hZ.pow_const 2).aestronglyMeasurable]
  change ∫ p, Z (Ψ p) ^ 2 ∂_ ≤ _
  simp only [hZΨ]
  rw [integral_prod _ hmem.integrable_sq, ObsModel.energy, ← integral_const_mul]
  have hV2 : Integrable (fun η => V η ⬝ᵥ (M.mobility R *ᵥ V η)) (M.etaLaw R h) :=
    integrable_finsetSum _ fun x _ => (hV₂ x).integrable_mul (memLp_finsetSum _ fun y _ => (hV₂ y).const_mul (M.mobility R x y))
  refine integral_mono hmem.integrable_sq.integral_prod_left (hV2.const_mul _) fun η => ?_
  have e (z : M.Fld) : (A *ᵥ z) ⬝ᵥ V η = (Aᵀ *ᵥ V η) ⬝ᵥ z := by rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [e]
  rw [integral_dotProduct_sq hC, ← e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
  change V η ⬝ᵥ ((A * noiseCov M ρ R * Aᵀ) *ᵥ V η) ≤ _
  rw [noiseCov, hcov]
  have h1 := (Matrix.le_iff.1 hle).dotProduct_mulVec_nonneg (V η)
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  exact sub_nonneg.1 h1

end Phi44Eps.Proofs.TwoScale
