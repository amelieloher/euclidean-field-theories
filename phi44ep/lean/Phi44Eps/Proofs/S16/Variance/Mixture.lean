module

public import Phi44Eps.Statements.S16.Facts
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Tower
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Probability.Moments.Variance

/-!
# Mixtures of laws, and the law of `(φ,η)` as a mixture

Paper `paper/phi44eps.tex`, lines 5992 and 6473. For a law `μ` and a Markov kernel `κ` the variance for the mixture `κ ∘ₘ μ = ∫ κ k dμ(k)` is the mean of the variances for the laws `κ k` and the variance of the
conditional mean (`total_variance`). By the tower formula the law of `(φ,η)` under `E_{R,h}` is the mixture over `h_t = k` of its laws under `E_{t,k}` (`exists_fieldEtaKernel`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsVariance

section Mixture

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {κ : Kernel E F}

theorem integrable_mean {f : F → ℝ} (hf : Integrable f (κ ∘ₘ μ)) : Integrable (fun k => ∫ y, f y ∂κ k) μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf
  simpa using hf.integral_comp

theorem integral_mean {f : F → ℝ} (hf : Integrable f (κ ∘ₘ μ)) : ∫ k, ∫ y, f y ∂κ k ∂μ = ∫ y, f y ∂(κ ∘ₘ μ) := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf, Kernel.const_apply]

theorem ae_memLp {f : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) : ∀ᵐ k ∂μ, MemLp f 2 (κ k) := by
  have h1 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  filter_upwards [((Measure.integrable_comp_iff h1.aestronglyMeasurable).1 h1).1, Measure.ae_ae_of_ae_comp hf.aestronglyMeasurable.ae_eq_mk] with k hk hm
  exact (memLp_two_iff_integrable_sq_norm ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk, hm⟩).2 hk

/-- The mean of an `L²` function is an `L²` function. -/
theorem memLp_mean [IsMarkovKernel κ] [IsProbabilityMeasure μ] {f : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) : MemLp (fun k => ∫ y, f y ∂κ k) 2 μ := by
  have hi := hf.integrable one_le_two
  have hm := (integrable_mean hi).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ((integrable_mean hf.integrable_sq).mono' (hm.pow 2) ?_)
  filter_upwards [ae_memLp hf] with k hk
  have h1 := variance_nonneg f (κ k)
  rw [variance_eq_sub hk] at h1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.1 h1

/-- **The covariance for a mixture.** -/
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

/-- **The variance for a mixture.** -/
theorem total_variance [IsMarkovKernel κ] [IsProbabilityMeasure μ] {f : F → ℝ} (hf : MemLp f 2 (κ ∘ₘ μ)) :
    Integrable (fun k => Var[f; κ k]) μ ∧ Var[f; κ ∘ₘ μ] = ∫ k, Var[f; κ k] ∂μ + Var[fun k => ∫ y, f y ∂κ k; μ] := by
  obtain ⟨h1, h2⟩ := total_covariance hf hf
  have e : (fun k => cov[f, f; κ k]) =ᵐ[μ] fun k => Var[f; κ k] := by
    filter_upwards [ae_memLp hf] with k hk using covariance_self hk.aestronglyMeasurable.aemeasurable
  refine ⟨h1.congr e, ?_⟩
  rw [← covariance_self hf.aestronglyMeasurable.aemeasurable, h2, integral_congr_ae e, covariance_self (memLp_mean hf).aestronglyMeasurable.aemeasurable]

end Mixture

/-! ### The variance as a quadratic form -/

section Form

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Cauchy–Schwarz inequality for the covariance. -/
theorem sq_covariance_le [IsFiniteMeasure μ] {f f' : Ω → ℝ} (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) : cov[f, f'; μ] ^ 2 ≤ Var[f; μ] * Var[f'; μ] := by
  have h (c : ℝ) : 0 ≤ Var[f'; μ] * (c * c) + 2 * cov[f, f'; μ] * c + Var[f; μ] := by
    have h1 := variance_nonneg (f + c • f') μ
    rw [variance_add hf (hf'.const_smul c), covariance_smul_right, variance_smul] at h1
    linarith
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith

/-- The difference of two variances. -/
theorem abs_variance_sub_le [IsFiniteMeasure μ] {f f' : Ω → ℝ} (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    |Var[f; μ] - Var[f'; μ]| ≤ δ * Var[f'; μ] + (1 + δ⁻¹) * Var[f - f'; μ] := by
  have hd := hf.sub hf'
  have h1 : Var[f; μ] = Var[f'; μ] + 2 * cov[f', f - f'; μ] + Var[f - f'; μ] := by
    rw [← variance_add hf' hd, add_sub_cancel]
  have h2 := sq_covariance_le hf' hd
  have a0 := variance_nonneg f' μ
  have d0 := variance_nonneg (f - f') μ
  set a := Var[f'; μ]
  set d := Var[f - f'; μ]
  set c := cov[f', f - f'; μ]
  have h3 : |2 * c| ≤ δ * a + δ⁻¹ * d := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h4 : (δ * a + δ⁻¹ * d) ^ 2 = (δ * a - δ⁻¹ * d) ^ 2 + 4 * (a * d) := by
      field_simp
      ring
    nlinarith [sq_nonneg (δ * a - δ⁻¹ * d)]
  rw [h1, show a + 2 * c + d - a = 2 * c + d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg d0]
  linarith

end Form

/-- **The law of `(φ,η)` is a mixture** (line 5992): the laws of `(φ,η)` under `E_{t,k}` form a Markov kernel, and their mixture over the law of `h_t` is the law of `(φ,η)` under `E_{R,h}`. -/
theorem exists_fieldEtaKernel {M : ObsModel} (hM : M.IsAdmissible) {t : ℝ} (ht : M.s₀ ≤ t) :
    ∃ κ : Kernel M.Fld (M.Fld × M.Fld), IsMarkovKernel κ ∧ (∀ k, κ k = M.fieldEtaLaw (.ofReal t) k) ∧
      ∀ (R : ℝ≥0∞) (h : M.Fld), IsChainBase R h → .ofReal t ≤ R → M.fieldEtaLaw R h = κ ∘ₘ M.obsLaw t R h := by
  obtain ⟨κ, hκ, e⟩ := ObsLaws.exists_pairKernel (N := M.N) (ε := M.ε) (lam := M.lam) hM.param.1 M.s₀ (hM.s₀_pos.trans_le ht)
  refine ⟨κ, hκ, e, fun R h hb hR => ?_⟩
  have h1 := ((observationTower M hM R h hb M.s₀ hM.s₀_pos ((ENNReal.ofReal_le_ofReal ht).trans hR)).2.2.2.1 t ht hR).2
  have h2 : (fun k => M.pairLaw M.s₀ (.ofReal t) k) = κ := (funext e).symm
  rw [h2] at h1
  exact h1

end Phi44Eps.Proofs.ObsVariance
