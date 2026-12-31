module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Proofs.Foundations.FormDomain.Basic
public import Phi44Eps.Proofs.Foundations.FormDomain.Mollify
import Phi44Eps.Proofs.Foundations.FormDomain.Multiplier
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The gradient in the form domain is the weak gradient

Square integrable functions for the law `e^{-U}` are locally integrable, since the density is bounded below on compact sets. Integrals against continuous functions with compact support converge along sequences
that converge in `L²` of the law. So the gradient in the form domain commutes with mollification (`HasFormGradient.fderiv_moll`): `∂(k ⋆ f) = k ⋆ V`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Phi44Eps.Proofs.FormDomain

variable {X : Type} [Fintype X] {U : (X → ℝ) → ℝ}

theorem locallyIntegrable_of_memLp (hU : Continuous U) [IsProbabilityMeasure (gibbsMeasure U)] {f : (X → ℝ) → ℝ} (hf : MemLp f 2 (gibbsMeasure U)) : LocallyIntegrable f := by
  have h₁ : Integrable f (gibbsMeasure U) := hf.integrable one_le_two
  rw [gibbsMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h₁
  have h₂ := (locallyIntegrableOn_univ.2 h₁.locallyIntegrable).continuousOn_smul isOpen_univ.isLocallyClosed (Real.continuous_exp.comp hU).continuousOn
  refine (locallyIntegrableOn_univ.1 h₂).congr (Eventually.of_forall fun φ => ?_)
  simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  simp

/-- Integrals against continuous functions with compact support converge. -/
theorem tendsto_integral_mul (hU : Continuous U) [IsProbabilityMeasure (gibbsMeasure U)] {ψ : (X → ℝ) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) {f : ℕ → (X → ℝ) → ℝ}
    {g : (X → ℝ) → ℝ} (hf : ∀ n, MemLp (f n) 2 (gibbsMeasure U)) (hg : MemLp g 2 (gibbsMeasure U)) (h : Tendsto (fun n => eLpNorm (f n - g) 2 (gibbsMeasure U)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ φ, ψ φ * f n φ) atTop (𝓝 (∫ φ, ψ φ * g φ)) := by
  have hw : Continuous fun φ => ψ φ * Real.exp (U φ) := by fun_prop
  obtain ⟨B, hB⟩ := hw.bounded_above_of_compact_support hc.mul_right
  have e (u : (X → ℝ) → ℝ) : ∫ φ, ψ φ * u φ = ∫ φ, ψ φ * Real.exp (U φ) * u φ ∂gibbsMeasure U := by
    rw [gibbsMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have h₁ : Real.exp (-U φ) * Real.exp (U φ) = 1 := by rw [← Real.exp_add]; simp
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    linear_combination (-(ψ φ * u φ)) * h₁
  have hb {u : (X → ℝ) → ℝ} (hu : AEStronglyMeasurable u (gibbsMeasure U)) : eLpNorm (fun φ => ψ φ * Real.exp (U φ) * u φ) 2 (gibbsMeasure U) ≤ ENNReal.ofReal B * eLpNorm u 2 (gibbsMeasure U) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hw.aestronglyMeasurable.mul hu) (Eventually.of_forall fun φ => by
      refine (norm_mul _ _).trans_le ?_
      exact mul_le_mul_of_nonneg_right (hB φ) (norm_nonneg _)) _
  have hi {u : (X → ℝ) → ℝ} (hu : MemLp u 2 (gibbsMeasure U)) : Integrable (fun φ => ψ φ * Real.exp (U φ) * u φ) (gibbsMeasure U) :=
    MemLp.integrable one_le_two ((hb hu.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu))
  simp_rw [e]
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun n => hi (hf n)) ?_
  have hz : Tendsto (fun n => ENNReal.ofReal B * eLpNorm (f n - g) 2 (gibbsMeasure U)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) fun n => ?_
  refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (le_of_eq_of_le (congrArg (eLpNorm · 2 (gibbsMeasure U)) ?_) (hb ((hf n).sub hg).aestronglyMeasurable))
  funext φ
  simp only [Pi.sub_apply]
  ring

theorem memLp_component {μ : Measure (X → ℝ)} {V : (X → ℝ) → EuclideanSpace ℝ X} (hV : MemLp V 2 μ) (x : X) : MemLp (fun φ => (V φ).ofLp x) 2 μ :=
  hV.mono ((EuclideanSpace.proj (𝕜 := ℝ) x).continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable) (Eventually.of_forall fun φ => PiLp.norm_apply_le (V φ) x)

variable [DecidableEq X]

/-- Mollification commutes with the gradient of the form domain. -/
theorem HasFormGradient.fderiv_moll (hU : Continuous U) [IsProbabilityMeasure (gibbsMeasure U)] {f : (X → ℝ) → ℝ} {V : (X → ℝ) → EuclideanSpace ℝ X} (h : HasFormGradient (gibbsMeasure U) f V)
    (j : ℕ) (p : X → ℝ) (x : X) : fderiv ℝ (moll j f) p (Pi.single x 1) = moll j (fun φ => (V φ).ofLp x) p := by
  obtain ⟨F, hF₁, hF₂⟩ := h.exists_seq
  obtain ⟨hf, hV, -⟩ := h
  have hFt (n : ℕ) := hasFormGradient_testFunction (μ := gibbsMeasure U) (F n)
  have hm (n : ℕ) : MemLp (F n).1 2 (gibbsMeasure U) := (hFt n).choose
  have hm' (n : ℕ) : MemLp (gradE (F n).1) 2 (gibbsMeasure U) := (hFt n).choose_spec.choose
  have hk : ContDiff ℝ 1 (mollKernel X j) := (mollKernel_contDiff j).of_le (by simp)
  have hks : HasCompactSupport fun t => mollKernel X j (p - t) := (mollKernel_hasCompactSupport j).comp_homeomorph (Homeomorph.subLeft p)
  have hks' : HasCompactSupport fun t => fderiv ℝ (mollKernel X j) (p - t) (Pi.single x 1) :=
    ((mollKernel_hasCompactSupport j).fderiv_apply ℝ (Pi.single x 1)).comp_homeomorph (Homeomorph.subLeft p)
  have t₁ := tendsto_integral_mul hU (((hk.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply continuous_const) hks' hm hf hF₁
  have hx : Tendsto (fun n => eLpNorm ((fun φ => (gradE (F n).1 φ).ofLp x) - fun φ => (V φ).ofLp x) 2 (gibbsMeasure U)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF₂ (fun _ => zero_le) fun n =>
      eLpNorm_mono ((memLp_component (hm' n) x).sub (memLp_component hV x)).aestronglyMeasurable fun φ => PiLp.norm_apply_le ((gradE (F n).1 - V) φ) x
  have t₂ := tendsto_integral_mul hU (hk.continuous.comp (continuous_const.sub continuous_id)) hks (fun n => memLp_component (hm' n) x) (memLp_component hV x) hx
  rw [moll_fderiv_kernel j (locallyIntegrable_of_memLp hU hf), moll_eq_swap]
  refine tendsto_nhds_unique t₁ (t₂.congr fun n => ?_)
  obtain ⟨L, hL⟩ := ((F n).2.1).lipschitzWith_of_hasCompactSupport (F n).2.2 (by simp)
  have e := moll_fderiv j hL p (Pi.single x 1)
  rw [moll_fderiv_kernel j (F n).2.1.continuous.locallyIntegrable, moll_eq_swap] at e
  exact e.symm

end Phi44Eps.Proofs.FormDomain
