module
public import YMFlow.M2.Proofs.Composed.Smooth
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15

/-!
# The conditional laws `μ_V` and their derivatives in `V` (p.exactstep, 02:188)

For a probability measure `ν` and a transition density `p(x, V) = e^{-τ(x, V)}` which is regular in `V` and
lies between two positive constants, `tilt ν p V` is the law with the density `p(·, V)`, normalised. If
`e^{-H(V)} = ∫ p(x, V) dν(x)`, then `Hess H = E_V[Hess τ] - var_V[∂_Bτ]` (`vHess_energy`) and the derivative of
`E_V[G]` along `e^{tB}V` is `-cov_V[G, ∂_Bτ]` (`hasDerivAt_tilt`).
-/

@[expose] public section

noncomputable section

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.Composed

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X]

namespace Trans

variable {p τ : X → (ι → SU N) → ℝ} (h : Lib.Taylor.Trans p τ) {ν : Measure X} [IsFiniteMeasure ν] [NeZero ν]
include h

omit [NeZero ν] in
theorem integrable (V : ι → SU N) : Integrable (fun x => p x V) ν := by
  obtain ⟨c, A, _, hb⟩ := h.bdd
  exact Integrable.of_bound (h.meas V).aestronglyMeasurable A (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (h.pos x V)]; exact (hb x V).2)

theorem ZZ_pos (V : ι → SU N) : 0 < Lib.Taylor.ZZ ν p V := by
  obtain ⟨c, A, hc, hb⟩ := h.bdd
  have := integral_mono (integrable_const c) ((YMFlow.M2.Proofs.Composed.Trans.integrable h (ν := ν)) V) fun x => (hb x V).1
  rw [integral_const, smul_eq_mul] at this
  have hν : 0 < ν.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (NeZero.ne _ ∘ Measure.measure_univ_eq_zero.1) (measure_ne_top _ _)
  exact (mul_pos hν hc).trans_le this

omit [NeZero ν] in
theorem mass (V : ι → SU N) :
    (ν.withDensity fun x => ENNReal.ofReal (p x V)) Set.univ = ENNReal.ofReal (Lib.Taylor.ZZ ν p V) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Lib.Taylor.ZZ,
    ofReal_integral_eq_lintegral_ofReal ((YMFlow.M2.Proofs.Composed.Trans.integrable h) V)
      (Eventually.of_forall fun x => (h.pos x V).le)]

theorem isProb (V : ι → SU N) : IsProbabilityMeasure (Lib.Taylor.tilt ν p V) := by
  refine ⟨?_⟩
  unfold Lib.Taylor.tilt
  rw [Measure.smul_apply, (YMFlow.M2.Proofs.Composed.Trans.mass h), smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ((YMFlow.M2.Proofs.Composed.Trans.ZZ_pos h) V)).ne' ENNReal.ofReal_ne_top

theorem integral_tilt (V : ι → SU N) (f : X → ℝ) :
    ∫ x, f x ∂(Lib.Taylor.tilt ν p V) = (Lib.Taylor.ZZ ν p V)⁻¹ * ∫ x, f x * p x V ∂ν := by
  have e := Lib.Taylor.integral_tilt_aux (ν := ν) (f := f) (h.meas V) fun x => (h.pos x V).le
  unfold Lib.Taylor.tilt
  rw [integral_smul_measure, (YMFlow.M2.Proofs.Composed.Trans.mass h), e,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal ((YMFlow.M2.Proofs.Composed.Trans.ZZ_pos h) V).le, smul_eq_mul]

omit [NeZero ν] in
theorem hasDerivAt_num2 (V : ι → SU N) (B : ι → Lie N) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, HS.vDeriv (p x) (HS.expMul (t • B) V) B ∂ν)
      (∫ x, HS.vHess (p x) (HS.expMul (t • B) V) B ∂ν) t := by
  obtain ⟨C, _, hC⟩ := h.regp.deriv_bounds
  have := Lib.Taylor.hasDerivAt_integral_mul (integrable_const (1 : ℝ) (μ := ν))
    (q := fun x t => HS.vDeriv (p x) (HS.expMul (t • B) V) B)
    (q' := fun x t => HS.vHess (p x) (HS.expMul (t • B) V) B)
    (fun t => h.regp.measurable_vDeriv h.meas _ B)
    (fun t => h.regp.measurable_vHess h.meas _ B)
    (fun x t => Lib.Taylor.hasDerivAt_curve2 (Lib.Taylor.contDiff_curve (h.regp.smooth x V) B) t)
    (fun x t => (hC _ _ _).1) (fun x t => (hC _ _ _).2) t
  simpa only [one_mul] using this

omit [NeZero ν] in
theorem hasDerivAt_ZZ (V : ι → SU N) (B : ι → Lie N) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Lib.Taylor.ZZ ν p (HS.expMul (t • B) V))
      (∫ x, HS.vDeriv (p x) (HS.expMul (t • B) V) B ∂ν) t := by
  have := h.hasDerivAt_num (integrable_const (1 : ℝ) (μ := ν)) V B t
  simp only [one_mul] at this
  exact this

section Score

variable (V : ι → SU N) (B : ι → Lie N)

/-- `∂_B H = E_V[∂_Bτ]` for `e^{-H} = ∫ p dν`. -/
theorem vDeriv_energy {H : (ι → SU N) → ℝ} (hH : ∀ V, Real.exp (-H V) = Lib.Taylor.ZZ ν p V)
    (hs : ContDiff ℝ ∞ (fun a : ι → Lie N => H (HS.expMul a V))) :
    HS.vDeriv H V B = ∫ x, HS.vDeriv (τ x) V B ∂(Lib.Taylor.tilt ν p V) := by
  have hZ := (YMFlow.M2.Proofs.Composed.Trans.ZZ_pos h (ν := ν)) V
  have hZf : (fun V => Real.exp (-H V)) = Lib.Taylor.ZZ ν p := funext hH
  have d1 := Lib.Taylor.vDeriv_exp_neg (Lib.Taylor.contDiff_curve hs B)
  rw [hZf, hH V] at d1
  have z1 : HS.vDeriv (Lib.Taylor.ZZ ν p) V B = ∫ x, HS.vDeriv (p x) V B ∂ν := by
    have := ((YMFlow.M2.Proofs.Composed.Trans.hasDerivAt_ZZ h (ν := ν)) V B 0).deriv
    rw [zero_smul, Lib.SUChart.expMul_zero] at this
    exact this
  have mul_tilt : ∀ f : X → ℝ, ∫ x, f x * p x V ∂ν = Lib.Taylor.ZZ ν p V * ∫ x, f x ∂(Lib.Taylor.tilt ν p V) := fun f => by
    rw [(YMFlow.M2.Proofs.Composed.Trans.integral_tilt h), ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  have e1 : ∫ x, HS.vDeriv (p x) V B ∂ν =
      -(Lib.Taylor.ZZ ν p V * ∫ x, HS.vDeriv (τ x) V B ∂(Lib.Taylor.tilt ν p V)) := by
    rw [← mul_tilt, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [h.vDeriv_p]; ring)
  rw [z1, e1] at d1
  exact mul_left_cancel₀ hZ.ne' (by linarith)

/-- `Hess H = E_V[Hess τ] - var_V[∂_Bτ]` for `e^{-H} = ∫ p dν`. -/
theorem vHess_energy {H : (ι → SU N) → ℝ} (hH : ∀ V, Real.exp (-H V) = Lib.Taylor.ZZ ν p V)
    (hs : ContDiff ℝ ∞ (fun a : ι → Lie N => H (HS.expMul a V))) :
    HS.vHess H V B = ∫ x, HS.vHess (τ x) V B ∂(Lib.Taylor.tilt ν p V) -
      ∫ x, (HS.vDeriv (τ x) V B - ∫ y, HS.vDeriv (τ y) V B ∂(Lib.Taylor.tilt ν p V)) ^ 2 ∂(Lib.Taylor.tilt ν p V) := by
  haveI := (YMFlow.M2.Proofs.Composed.Trans.isProb h (ν := ν)) V
  have hZ := (YMFlow.M2.Proofs.Composed.Trans.ZZ_pos h (ν := ν)) V
  have hZf : (fun V => Real.exp (-H V)) = Lib.Taylor.ZZ ν p := funext hH
  have hc := Lib.Taylor.contDiff_curve hs B
  have d1 := Lib.Taylor.vDeriv_exp_neg hc
  have d2 := Lib.Taylor.vHess_exp_neg hc
  rw [hZf, hH V] at d1 d2
  have z1 : HS.vDeriv (Lib.Taylor.ZZ ν p) V B = ∫ x, HS.vDeriv (p x) V B ∂ν := by
    have := ((YMFlow.M2.Proofs.Composed.Trans.hasDerivAt_ZZ h (ν := ν)) V B 0).deriv
    rw [zero_smul, Lib.SUChart.expMul_zero] at this
    exact this
  have z2 : HS.vHess (Lib.Taylor.ZZ ν p) V B = ∫ x, HS.vHess (p x) V B ∂ν := by
    have := Lib.Taylor.vHess_of_hasDerivAt ((YMFlow.M2.Proofs.Composed.Trans.hasDerivAt_ZZ h (ν := ν)) V B) ((YMFlow.M2.Proofs.Composed.Trans.hasDerivAt_num2 h) V B 0)
    rw [zero_smul, Lib.SUChart.expMul_zero] at this
    exact this
  have hs1 : Integrable (fun x => HS.vDeriv (τ x) V B) (Lib.Taylor.tilt ν p V) :=
    (h.memLp_score V B).integrable le_rfl
  have hs2 := h.integrable_mul_score V B hs1
  have hv := Lib.Taylor.cov_expand hs1 hs1 hs2
  have mul_tilt : ∀ f : X → ℝ, ∫ x, f x * p x V ∂ν = Lib.Taylor.ZZ ν p V * ∫ x, f x ∂(Lib.Taylor.tilt ν p V) := fun f => by
    rw [(YMFlow.M2.Proofs.Composed.Trans.integral_tilt h), ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  have e1 : ∫ x, HS.vDeriv (p x) V B ∂ν =
      -(Lib.Taylor.ZZ ν p V * ∫ x, HS.vDeriv (τ x) V B ∂(Lib.Taylor.tilt ν p V)) := by
    rw [← mul_tilt, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [h.vDeriv_p]; ring)
  have e2 : ∫ x, HS.vHess (p x) V B ∂ν = Lib.Taylor.ZZ ν p V *
      (∫ x, HS.vDeriv (τ x) V B * HS.vDeriv (τ x) V B ∂(Lib.Taylor.tilt ν p V) -
        ∫ x, HS.vHess (τ x) V B ∂(Lib.Taylor.tilt ν p V)) := by
    rw [← integral_sub hs2 (h.integrable_hess V B), ← mul_tilt]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [h.vHess_p]; ring)
  rw [z1, e1] at d1
  rw [z2, e2] at d2
  simp only [pow_two]
  rw [hv]
  have f1 : HS.vDeriv H V B = ∫ x, HS.vDeriv (τ x) V B ∂(Lib.Taylor.tilt ν p V) :=
    mul_left_cancel₀ hZ.ne' (by linarith)
  have f2 : HS.vDeriv H V B ^ 2 - HS.vHess H V B =
      ∫ x, HS.vDeriv (τ x) V B * HS.vDeriv (τ x) V B ∂(Lib.Taylor.tilt ν p V) -
        ∫ x, HS.vHess (τ x) V B ∂(Lib.Taylor.tilt ν p V) := mul_left_cancel₀ hZ.ne' (by linarith)
  rw [f1] at f2
  linarith

end Score

end Trans

end YMFlow.M2.Proofs.Composed
