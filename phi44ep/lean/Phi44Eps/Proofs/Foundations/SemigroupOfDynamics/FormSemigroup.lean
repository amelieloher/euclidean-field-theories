module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The equation of the semigroup of the form, seen through the resolvent

With `R = κ(κ - 𝓛)⁻¹` the semigroup `P_t = e^{t𝓛}` satisfies `d/dt ⟨R h, P_t f⟩ = -κ ⟨h - R h, P_t f⟩` for `t > 0`. This follows from `R = ∫₀^∞ κe^{-κs} P_s ds` and the semigroup property, by which
`⟨h, R P_t f⟩ = e^{κt} ∫_t^∞ κe^{-κr} ⟨h, P_r f⟩ dr`.

Background for paper `paper/phi44eps.tex`, lines 5673, 8106.
-/

public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace Phi44Eps.Proofs.SemigroupOfDynamics

/-- The derivative of `t ↦ ∫₀^∞ κe^{-κs} p(s+t) ds`. -/
private theorem hasDerivAt_laplace {κ M : ℝ} (hκ : 0 < κ) {p : ℝ → ℝ} (hc : Continuous p) (hM : ∀ s, |p s| ≤ M) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in Ioi (0 : ℝ), κ * Real.exp (-κ * s) * p (s + t)) (κ * (∫ s in Ioi (0 : ℝ), κ * Real.exp (-κ * s) * p (s + t)) - κ * p t) t := by
  let g : ℝ → ℝ := fun r => κ * Real.exp (-κ * r) * p r
  have hgc : Continuous g := by fun_prop
  have hgi (a : ℝ) : IntegrableOn g (Ioi a) := by
    have h : IntegrableOn (fun r => κ * M * Real.exp (-κ * r)) (Ioi a) := (exp_neg_integrableOn_Ioi a hκ).const_mul _
    refine h.mono' hgc.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc κ * Real.exp (-κ * r) * |p r| ≤ κ * Real.exp (-κ * r) * M := mul_le_mul_of_nonneg_left (hM r) (by positivity)
      _ = κ * M * Real.exp (-κ * r) := by ring
  have e (t : ℝ) : ∫ s in Ioi (0 : ℝ), κ * Real.exp (-κ * s) * p (s + t) = Real.exp (κ * t) * ((∫ r in Ioi (0 : ℝ), g r) - ∫ r in (0 : ℝ)..t, g r) := by
    have h1 : ∫ r in Ioi t, g r = (∫ r in Ioi (0 : ℝ), g r) - ∫ r in (0 : ℝ)..t, g r := by
      rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hgi 0) (hgi t)]
      ring
    have h2 := (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t) g (Ioi t)
    rw [show (fun s : ℝ => s + t) ⁻¹' Ioi t = Ioi 0 by ext s; simp] at h2
    rw [← h1, ← h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have h3 : Real.exp (-κ * s) = Real.exp (κ * t) * Real.exp (-κ * (s + t)) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [g]
    rw [h3]
    ring
  have hE : HasDerivAt (fun t : ℝ => Real.exp (κ * t)) (Real.exp (κ * t) * κ) t := by
    simpa using ((hasDerivAt_id t).const_mul κ).exp
  have hI : HasDerivAt (fun t => (∫ r in Ioi (0 : ℝ), g r) - ∫ r in (0 : ℝ)..t, g r) (-g t) t :=
    (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub _
  rw [e t, funext e]
  refine (hE.mul hI).congr_deriv ?_
  have h4 : Real.exp (κ * t) * Real.exp (-κ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  simp only [g]
  linear_combination (-κ * p t) * h4

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `d/dt ⟨R h, P_t f⟩ = -κ ⟨h - R h, P_t f⟩` for the semigroup of the form. -/
theorem hasDerivAt_diffusionSemigroup {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) {κ : ℝ} (hκ : 0 < κ)
    (f h : Lp ℝ 2 (gibbsMeasure U)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ⟪Semigroup.resolventCLM B (gibbsMeasure U) κ h, diffusionSemigroup B (gibbsMeasure U) s f⟫_ℝ)
      (-κ * ⟪h - Semigroup.resolventCLM B (gibbsMeasure U) κ h, diffusionSemigroup B (gibbsMeasure U) t f⟫_ℝ) t := by
  have H := (diffusionSemigroupProperties X B U hB hU (gibbsMeasure U) rfl hP).2
  let p : ℝ → ℝ := fun s => ⟪h, diffusionSemigroup B (gibbsMeasure U) (max s 0) f⟫_ℝ
  have hpc : Continuous p := continuous_const.inner ((H f).2.2.2.2.2.1.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0)
  have hpM (s : ℝ) : |p s| ≤ ‖h‖ * ‖f‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((H f).2.2.2.2.1 _ (le_max_right s 0)) (norm_nonneg _))
  have key {t : ℝ} (ht : 0 ≤ t) : ⟪Semigroup.resolventCLM B (gibbsMeasure U) κ h, diffusionSemigroup B (gibbsMeasure U) t f⟫_ℝ = ∫ s in Ioi (0 : ℝ), κ * Real.exp (-κ * s) * p (s + t) := by
    let v := diffusionSemigroup B (gibbsMeasure U) t f
    have hi : IntegrableOn (fun s : ℝ => (κ * Real.exp (-κ * s)) • diffusionSemigroup B (gibbsMeasure U) s v) (Ioi 0) := by
      have hb : IntegrableOn (fun r => κ * ‖v‖ * Real.exp (-κ * r)) (Ioi 0) := (exp_neg_integrableOn_Ioi 0 hκ).const_mul _
      have hco : ContinuousOn (fun s : ℝ => (κ * Real.exp (-κ * s)) • diffusionSemigroup B (gibbsMeasure U) s v) (Ioi 0) :=
        (by fun_prop : Continuous fun s : ℝ => κ * Real.exp (-κ * s)).continuousOn.smul ((H v).2.2.2.2.2.1.mono Ioi_subset_Ici_self)
      refine hb.mono' (hco.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_))
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc κ * Real.exp (-κ * s) * ‖diffusionSemigroup B (gibbsMeasure U) s v‖ ≤ κ * Real.exp (-κ * s) * ‖v‖ :=
            mul_le_mul_of_nonneg_left ((H v).2.2.2.2.1 s (le_of_lt hs)) (by positivity)
        _ = κ * ‖v‖ * Real.exp (-κ * s) := by ring
    rw [← Semigroup.inner_resolventCLM B hκ, Semigroup.resolventCLM_apply, (H v).2.2.2.2.2.2 κ hκ, ← integral_inner hi h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 ≤ s := le_of_lt hs
    simp only [p, v, max_eq_left (add_nonneg hs0 ht), real_inner_smul_right]
    rw [(H f).2.2.1 s t hs0 ht]
  have hd := (hasDerivAt_laplace hκ hpc hpM t).congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun s hs => key (le_of_lt hs))
  refine hd.congr_deriv ?_
  rw [← key ht.le, inner_sub_left]
  simp only [p, max_eq_left ht.le]
  ring

end Phi44Eps.Proofs.SemigroupOfDynamics
