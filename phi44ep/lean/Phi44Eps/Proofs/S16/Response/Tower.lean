module

public import Phi44Eps.Statements.S16.Facts
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Tower
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Variance

/-!
# Mixtures of laws, and the law of `η` as a mixture

Paper `paper/phi44eps.tex`, lines 5992 and 6218. For a law `μ` and a Markov kernel `κ` the mixture is `κ ∘ₘ μ = ∫ κ k dμ(k)`. The covariance for the mixture is the mean of the covariances for the laws `κ k` and the
covariance of the two conditional means (`total_covariance`). By the tower formula the law of `η` under `E_{R,h}` is the mixture over `h_ρ = k` of the laws of `η` under `E_{ρ,k}` (`exists_etaKernel`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsResponse

section Mixture

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {κ : Kernel E F}

theorem integrable_mean {f : F → ℝ} (hf : Integrable f (κ ∘ₘ μ)) : Integrable (fun k => ∫ y, f y ∂κ k) μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf
  simpa using hf.integral_comp

theorem integral_mean {f : F → ℝ} (hf : Integrable f (κ ∘ₘ μ)) : ∫ k, ∫ y, f y ∂κ k ∂μ = ∫ y, f y ∂(κ ∘ₘ μ) := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf, Kernel.const_apply]

theorem ae_memLp {G : Type*} [NormedAddCommGroup G] {f : F → G} (hf : MemLp f 2 (κ ∘ₘ μ)) : ∀ᵐ k ∂μ, MemLp f 2 (κ k) := by
  have h1 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  filter_upwards [((Measure.integrable_comp_iff h1.aestronglyMeasurable).1 h1).1, Measure.ae_ae_of_ae_comp hf.aestronglyMeasurable.ae_eq_mk] with k hk hm
  exact (memLp_two_iff_integrable_sq_norm ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk, hm⟩).2 hk

/-- The mean of an `L²` function is an `L²` function: `(∫ f)² ≤ ∫ f²`. -/
theorem memLp_mean [IsMarkovKernel κ] {f : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) [IsFiniteMeasure μ] : MemLp (fun k => ∫ y, f y ∂κ k) 2 μ := by
  have hi : Integrable f (κ ∘ₘ μ) := hf.integrable one_le_two
  have hm := (integrable_mean hi).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ((integrable_mean hf.integrable_sq).mono' (hm.pow 2) ?_)
  filter_upwards [ae_memLp hf] with k hk
  have h1 := variance_nonneg f (κ k)
  rw [variance_eq_sub hk] at h1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.1 h1

/-- **The covariance for a mixture** (line 6218). -/
theorem total_covariance [IsMarkovKernel κ] [IsProbabilityMeasure μ] {f f' : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) (hf' : MemLp f' 2 (κ ∘ₘ μ)) :
    Integrable (fun k => cov[f, f'; κ k]) μ ∧ cov[f, f'; κ ∘ₘ μ] = ∫ k, cov[f, f'; κ k] ∂μ + cov[fun k => ∫ y, f y ∂κ k, fun k => ∫ y, f' y ∂κ k; μ] := by
  have hm := memLp_mean hf
  have hm' := memLp_mean hf'
  have h1 : Integrable (fun y => f y * f' y) (κ ∘ₘ μ) := hf.integrable_mul hf'
  have h2 : Integrable (fun k => (∫ y, f y ∂κ k) * ∫ y, f' y ∂κ k) μ := hm.integrable_mul hm'
  have e : (fun k => cov[f, f'; κ k]) =ᵐ[μ] fun k => (∫ y, f y * f' y ∂κ k) - (∫ y, f y ∂κ k) * ∫ y, f' y ∂κ k := by
    filter_upwards [ae_memLp hf, ae_memLp hf'] with k hk hk'
    rw [covariance_eq_sub hk hk']
    rfl
  refine ⟨((integrable_mean h1).sub h2).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_sub (integrable_mean h1) h2, integral_mean h1, covariance_eq_sub hf hf', covariance_eq_sub hm hm', integral_mean (hf.integrable one_le_two),
    integral_mean (hf'.integrable one_le_two)]
  simp only [Pi.mul_apply]
  ring

end Mixture

/-- **The law of `η` is a mixture** (line 5992): the laws of `η` under `E_{ρ,k}` form a Markov kernel, and their mixture over the law of `h_ρ` is the law of `η` under `E_{R,h}`. -/
theorem exists_etaKernel {M : ObsModel} (hM : M.IsAdmissible) {ρ : ℝ} (hρ : M.s₀ ≤ ρ) :
    ∃ κ : Kernel M.Fld M.Fld, IsMarkovKernel κ ∧ (∀ k, κ k = M.etaLaw (.ofReal ρ) k) ∧
      ∀ (R : ℝ≥0∞) (h : M.Fld), IsChainBase R h → .ofReal ρ ≤ R → M.etaLaw R h = κ ∘ₘ M.obsLaw ρ R h := by
  obtain ⟨κ, hκ, e⟩ := ObsLaws.exists_pairKernel (N := M.N) (ε := M.ε) (lam := M.lam) hM.param.1 M.s₀ (hM.s₀_pos.trans_le hρ)
  refine ⟨κ.map Prod.snd, Kernel.IsMarkovKernel.map _ measurable_snd, fun k => ?_, fun R h hb hR => ?_⟩
  · rw [Kernel.map_apply _ measurable_snd, e]
    rfl
  · have h1 := ((observationTower M hM R h hb M.s₀ hM.s₀_pos ((ENNReal.ofReal_le_ofReal hρ).trans hR)).2.2.2.1 ρ hρ hR).2
    have h2 : (fun k => M.pairLaw M.s₀ (.ofReal ρ) k) = κ := (funext e).symm
    rw [h2] at h1
    change (M.pairLaw M.s₀ R h).map Prod.snd = _
    rw [h1]
    exact Measure.map_comp _ _ measurable_snd

end Phi44Eps.Proofs.ObsResponse
