module

public import SigmaModel.Statements.Drift.MapRegularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Entrywise line estimates for `DriftMapRegularity`

The first derivative estimate at L2341–2348 supplies the endpoint difference
in the same weighted norm by the mean-value inequality.
-/

public section

open Set
open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

theorem lineBound_of_entrywise {d m : ℕ} {X : Type} {dist : X → X → ℝ}
    {c C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    {D : ℝ → Fin 2 → DriftTensor d X m}
    (hsmooth : ∀ p I w u, u ∈ Icc (0 : ℝ) 1 → ContDiffAt ℝ 3 (fun v => D v p I w) u)
    (hbound : ∀ p I w, (∀ a, ‖w a‖ ≤ 1) →
      ∀ j ≤ 3, ∀ u ∈ Icc (0 : ℝ) 1,
        Real.exp (c * ⨆ (a : Fin m) (b : Fin m), dist (I a) (I b)) *
          |iteratedDeriv j (fun v => D v p I w) u| ≤ C * δ ^ j) :
    DriftCorrectionLineBound dist c C (ENNReal.ofReal δ) D := by
  intro p
  refine ⟨fun I w u hu => (hsmooth p I w u hu).contDiffWithinAt, ?_, ?_⟩
  · intro j hj u hu
    rw [← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_mul hC]
    exact iSup_le fun I => iSup_le fun w => iSup_le fun hw =>
      ENNReal.ofReal_le_ofReal (hbound p I w hw j hj u hu)
  · rw [← ENNReal.ofReal_mul hC]
    refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
    apply ENNReal.ofReal_le_ofReal
    let E := Real.exp (c * ⨆ (a : Fin m) (b : Fin m), dist (I a) (I b))
    have hE : 0 < E := Real.exp_pos _
    have hdiff : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun v => D v p I w) u :=
      fun u hu => (hsmooth p I w u hu).differentiableAt (by norm_num)
    have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ‖deriv (fun v => D v p I w) u‖ ≤ C * δ / E := by
      intro u hu
      rw [le_div_iff₀ hE]
      simpa only [Real.norm_eq_abs, mul_comm _ E, ← iteratedDeriv_one, pow_one] using
        hbound p I w hw 1 (by decide) u hu
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
      (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
    change E * |D 1 p I w - D 0 p I w| ≤ C * δ
    rw [mul_comm, ← le_div_iff₀ hE]
    simpa only [sub_zero, norm_one, mul_one, Real.norm_eq_abs] using h

end SigmaModel.DriftMapRegularity
