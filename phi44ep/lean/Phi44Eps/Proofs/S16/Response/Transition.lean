module

public import Phi44Eps.Proofs.Foundations.FormDomain.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Phi44Eps.Proofs.S16.Response.Tower
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The form domain of a mixture

Paper `paper/phi44eps.tex`, line 6205. Let the law `κ ∘ₘ μ` be the mixture of the laws `κ k`. A function in the form domain of the mixture is in the form domain of `κ k` for almost every `k`, with the same gradient:
test functions which converge in `L²` of the mixture converge, along a subsequence, in `L²(κ k)` for almost every `k`. The paper uses this without a remark. No bound for the densities is needed.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsResponse

open FormDomain

/-- A sequence of functions whose integrals tend to zero has a subsequence that tends to zero almost everywhere. -/
private theorem exists_subseq_tendsto_zero {E : Type*} [MeasurableSpace E] {μ : Measure E} {G : ℕ → E → ℝ≥0∞} (hG : ∀ n, Measurable (G n))
    (h : Tendsto (fun n => ∫⁻ k, G n k ∂μ) atTop (𝓝 0)) : ∃ u : ℕ → ℕ, ∀ᵐ k ∂μ, Tendsto (fun j => G (u j) k) atTop (𝓝 0) := by
  have h1 (j : ℕ) : ∃ n, ∫⁻ k, G n k ∂μ ≤ 2⁻¹ ^ j := (h.eventually_le_const (ENNReal.pow_pos (by simp) j)).exists
  choose u hu using h1
  refine ⟨u, ?_⟩
  have h2 : ∫⁻ k, ∑' j, G (u j) k ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun j => (hG _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hu)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun j => hG (u j)) h2] with k hk using ENNReal.tendsto_atTop_zero_of_tsum_ne_top hk.ne

private theorem eLpNorm_two_eq {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G] {f : α → G} {ν : Measure α} (hf : AEStronglyMeasurable f ν) : eLpNorm f 2 ν = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hf]
  simp

private theorem tendsto_eLpNorm_iff {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G] {f : ℕ → α → G} {ν : Measure α} (hf : ∀ n, AEStronglyMeasurable (f n) ν) :
    Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0) ↔ Tendsto (fun n => ∫⁻ y, ‖f n y‖ₑ ^ (2 : ℝ) ∂ν) atTop (𝓝 0) := by
  simp only [fun n => eLpNorm_two_eq (hf n)]
  constructor
  · intro h
    have h1 := h.ennrpow_const 2
    simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), ENNReal.rpow_one, ENNReal.zero_rpow_of_pos (two_pos (α := ℝ))] using h1
  · intro h
    have h1 := h.ennrpow_const (1 / 2)
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h1

/-- **The form domain of a mixture** (line 6205). -/
theorem hasFormGradient_of_mixture {E X : Type*} [MeasurableSpace E] [Fintype X] [DecidableEq X] {μ : Measure E} {κ : Kernel E (X → ℝ)} [IsMarkovKernel κ] {f : (X → ℝ) → ℝ}
    {V : (X → ℝ) → EuclideanSpace ℝ X} (h : HasFormGradient (κ ∘ₘ μ) f V) : ∀ᵐ k ∂μ, HasFormGradient (κ k) f V := by
  obtain ⟨F, hF₁, hF₂⟩ := h.exists_seq
  obtain ⟨hf, hV, -⟩ := h
  -- measurable representatives
  let g := hf.aestronglyMeasurable.mk f
  let W := hV.aestronglyMeasurable.mk V
  have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hW : StronglyMeasurable W := hV.aestronglyMeasurable.stronglyMeasurable_mk
  have eg : f =ᵐ[κ ∘ₘ μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have eW : V =ᵐ[κ ∘ₘ μ] W := hV.aestronglyMeasurable.ae_eq_mk
  replace hF₁ : Tendsto (fun n => eLpNorm ((F n).1 - g) 2 (κ ∘ₘ μ)) atTop (𝓝 0) := hF₁.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub eg)
  replace hF₂ : Tendsto (fun n => eLpNorm (gradE (F n).1 - W) 2 (κ ∘ₘ μ)) atTop (𝓝 0) := hF₂.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub eW)
  have s₁ (n : ℕ) : StronglyMeasurable ((F n).1 - g) := (F n).2.1.continuous.stronglyMeasurable.sub hg
  have s₂ (n : ℕ) : StronglyMeasurable (gradE (F n).1 - W) := (gradE_continuous ((F n).2.1.of_le (by simp))).stronglyMeasurable.sub hW
  have m₁ (n : ℕ) : Measurable fun y => ‖((F n).1 - g) y‖ₑ ^ (2 : ℝ) := (s₁ n).enorm.pow_const _
  have m₂ (n : ℕ) : Measurable fun y => ‖(gradE (F n).1 - W) y‖ₑ ^ (2 : ℝ) := (s₂ n).enorm.pow_const _
  have hlim := ((tendsto_eLpNorm_iff fun n => (s₁ n).aestronglyMeasurable).1 hF₁).add ((tendsto_eLpNorm_iff fun n => (s₂ n).aestronglyMeasurable).1 hF₂)
  simp only [Measure.lintegral_bind κ.aemeasurable (m₁ _).aemeasurable, Measure.lintegral_bind κ.aemeasurable (m₂ _).aemeasurable, ← lintegral_add_left (m₁ _).lintegral_kernel, add_zero] at hlim
  obtain ⟨u, hu⟩ := exists_subseq_tendsto_zero (fun n => (m₁ n).lintegral_kernel.add (m₂ n).lintegral_kernel) hlim
  filter_upwards [hu, ae_memLp (hf.ae_eq eg), ae_memLp (hV.ae_eq eW), Measure.ae_ae_of_ae_comp eg, Measure.ae_ae_of_ae_comp eW] with k h1 h2 h3 h4 h5
  refine (HasFormGradient.of_tendsto (fun j => hasFormGradient_testFunction (F (u j))) h2 h3
    ((tendsto_eLpNorm_iff fun j => (s₁ _).aestronglyMeasurable).2 ?_) ((tendsto_eLpNorm_iff fun j => (s₂ _).aestronglyMeasurable).2 ?_)).congr (EventuallyEq.symm h4) (EventuallyEq.symm h5)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun _ => le_self_add
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun _ => le_add_self

end Phi44Eps.Proofs.ObsResponse
