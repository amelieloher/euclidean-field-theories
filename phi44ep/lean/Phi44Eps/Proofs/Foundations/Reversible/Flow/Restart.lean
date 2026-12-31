module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.ForcedGlobal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Restart and dependence on the past for the gradient diffusion

Consequences of pathwise uniqueness. The restart uses the future increments of the additive driver. The
solution up to the time of the restart depends only on the past of the driver.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set InnerProductSpace MeasureTheory
open scoped Gradient NNReal

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E]

/-- At time `s`, take the future path of increments, starting at zero. -/
@[expose] def semigroupShiftDriver (s : ℝ≥0) (w : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  ⟨fun t => w (s + t) - w s, (w.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

theorem semigroupShiftDriver_zero (s : ℝ≥0) (w : C(ℝ≥0, E)) :
    semigroupShiftDriver s w 0 = 0 := by
  change w (s + 0) - w s = 0
  rw [add_zero, sub_self]

variable [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Restarting at time `s` uses the state at `s` and the shifted driver. -/
theorem gradientDiffusionPath_restart
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (x : E) (w : C(ℝ≥0, E)) (s t : ℝ≥0) :
    let X := gradientDiffusionPath Ψ hΨ K hess x w
    X (s + t) = gradientDiffusionPath Ψ hΨ K hess (X s) (semigroupShiftDriver s w) t := by
  intro X
  let Z : C(ℝ≥0, E) := ⟨fun u => X (s + u), X.continuous.comp (continuous_const.add continuous_id)⟩
  let g (u : ℝ) := ∇ Ψ (X u.toNNReal)
  have hg : Continuous g := (Energy.contDiff_gradient hΨ (m := 1) (by norm_num)).continuous.comp
    (X.continuous.comp continuous_real_toNNReal)
  have hZ (u : ℝ≥0) : Z u = X s +
      (semigroupShiftDriver s w u - semigroupShiftDriver s w 0) -
      ∫ v in (0 : ℝ)..(u : ℝ), ∇ Ψ (Z v.toNNReal) := by
    have hu := gradientDiffusionPath_apply Ψ hΨ K hess x w (s + u)
    have hs := gradientDiffusionPath_apply Ψ hΨ K hess x w s
    change X (s + u) = x + (w (s + u) - w 0) -
      ∫ v in (0 : ℝ)..((s : ℝ) + (u : ℝ)), g v at hu
    change X s = x + (w s - w 0) - ∫ v in (0 : ℝ)..(s : ℝ), g v at hs
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 (s : ℝ)) (hg.intervalIntegrable (s : ℝ) ((s : ℝ) + (u : ℝ)))
    have htranslate : (∫ v in (0 : ℝ)..(u : ℝ), ∇ Ψ (Z v.toNNReal)) =
        ∫ v in (s : ℝ)..((s : ℝ) + (u : ℝ)), g v := by
      calc
        _ = ∫ v in (0 : ℝ)..(u : ℝ), g ((s : ℝ) + v) := by
          apply intervalIntegral.integral_congr
          intro v hv
          have hv' : v ∈ Icc (0 : ℝ) (u : ℝ) := by
            simpa only [uIcc_of_le (show (0 : ℝ) ≤ u from u.2)] using hv
          have he : ((s : ℝ) + v).toNNReal = s + v.toNNReal := by
            exact (Real.toNNReal_add (r := (s : ℝ)) (p := v) s.2 hv'.1).trans
              (congrArg (fun q : ℝ≥0 => q + v.toNNReal) Real.toNNReal_coe)
          change ∇ Ψ (X (s + v.toNNReal)) = ∇ Ψ (X ((s : ℝ) + v).toNNReal)
          rw [he]
        _ = _ := by
          rw [intervalIntegral.integral_comp_add_left, add_zero]
    rw [semigroupShiftDriver_zero, sub_zero, htranslate]
    change X (s + u) = X s + (w (s + u) - w s) -
      ∫ v in (s : ℝ)..((s : ℝ) + (u : ℝ)), g v
    rw [hu, hs, ← hsplit]
    abel
  have he := (Classical.choose_spec
    (conditionalDerivativeFlow_path_existsUnique Ψ hΨ K hess (X s) (semigroupShiftDriver s w))).2 Z hZ
  exact congrArg (fun q : C(ℝ≥0, E) => q t) he

/-- Drivers agreeing on the past give the same state at the terminal time. -/
theorem gradientDiffusionPath_eq_of_eqOn
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (x : E) (w v : C(ℝ≥0, E)) (s : ℝ≥0) (hw : EqOn w v (Iic s)) :
    gradientDiffusionPath Ψ hΨ K hess x w s = gradientDiffusionPath Ψ hΨ K hess x v s := by
  let X := gradientDiffusionPath Ψ hΨ K hess x w
  let Z := gradientDiffusionPath Ψ hΨ K hess x v
  let W (t : ℝ) := w t.toNNReal - w 0
  let V (t : ℝ) := v t.toNNReal - v 0
  let y (t : ℝ) := X t.toNNReal - W t
  let z (t : ℝ) := Z t.toNNReal - V t
  have hW (t : ℝ) (ht : t ∈ Icc 0 (s : ℝ)) : W t = V t := by
    have hs : t.toNNReal ≤ s := NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ ht.1]
      exact ht.2)
    change w t.toNNReal - w 0 = v t.toNNReal - v 0
    rw [hw hs, hw (zero_le : (0 : ℝ≥0) ≤ s)]
  have hy (t : ℝ) (ht : t ∈ Icc 0 (s : ℝ)) :
      HasDerivWithinAt y (-∇ Ψ (y t + W t)) (Icc 0 (s : ℝ)) t := by
    simpa only [y, sub_add_cancel] using
      gradientDiffusionPath_sub_forcing_hasDerivWithinAt Ψ hΨ K hess x w ht
  have hz (t : ℝ) (ht : t ∈ Icc 0 (s : ℝ)) :
      HasDerivWithinAt z (-∇ Ψ (z t + W t)) (Icc 0 (s : ℝ)) t := by
    rw [hW t ht]
    simpa only [z, sub_add_cancel] using
      gradientDiffusionPath_sub_forcing_hasDerivWithinAt Ψ hΨ K hess x v ht
  have h₀x : X 0 = x := by rw [gradientDiffusionPath_apply]; simp
  have h₀z : Z 0 = x := by rw [gradientDiffusionPath_apply]; simp
  have hh := semigroupSynchronous_norm_le hΨ hess s.2 W y z hy hz
  have h₀ : y 0 = z 0 := by
    simp only [y, z, Real.toNNReal_zero, h₀x, h₀z, W, V, sub_self, sub_zero]
  rw [h₀, sub_self, norm_zero, mul_zero] at hh
  have he : y s = z s := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  change X (s : ℝ).toNNReal - W s = Z (s : ℝ).toNNReal - V s at he
  rw [hW _ (right_mem_Icc.mpr s.2), Real.toNNReal_coe] at he
  exact sub_left_inj.mp he

end Phi44Eps.Proofs.Reversible.Flow
