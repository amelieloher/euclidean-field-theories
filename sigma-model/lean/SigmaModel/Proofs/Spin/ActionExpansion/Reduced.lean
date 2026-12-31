module

public import SigmaModel.Proofs.Spin.ActionExpansion.LocalRead
import Mathlib.Tactic.Ring

/-!
# Reduced chart action for SpinActionExpansion

L3297–L3302 define the perturbation. L3472–L3477 expand it after subtraction
of its value at zero input and the same output.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

theorem reducedPotential_eq {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (g : StepGrid) (e : Sph n) (hσ : 0 < D.σ) :
    let X := spinAux L r
    ∀ (z : X.Grp 0 × Fin n → ℝ) (w : X.Grp 1 × Fin n → ℝ),
    (∀ x, ‖spinChartProject e z x‖ ≤ D.σ ^ 20) →
    let q := spinChartReadAmbient e (spinNoise D.b) D.σ z
    let V := D.outputAt e w
    let Z := fun i : X.Grp 0 × Fin n => ((spinChartProject e z i.1 : Amb n) i.2)
    let Qw := fun i : X.Grp 0 × Fin n => ∑ Y, D.ops.avg Y i.1 * D.coords V Y i.2
    let H := spinCovCoords n (D.ops.gram ((X.per 0).step) D.c₀)
    D.reducedPotential g e (z, w) =
      D.action q - D.action (fun _ => e) -
      Real.log (X.locTransition (fun _ => g) (fun _ => D.b) 0 q V) +
      Real.log (X.locTransition (fun _ => g) (fun _ => D.b) 0 (fun _ => e) V) +
      ((∑ x, Real.log (1 - spinNoise D.b ^ 2 * ‖spinChartProject e z x‖ ^ 2)) / 2) -
      spinChartQuadratic H Qw Z := by
  intro X z w hz q V Z Qw H
  have hp : SpinAuxiliary.pole V = e := by
    simp [V, SpinAuxiliary.pole, SpinAuxiliary.outputAt]
  have hzero (x : X.Grp 0) : spinChartProject (X := X.Grp 0) e 0 x = 0 := by
    apply Subtype.ext
    have hzv : (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : Amb n) = 0 := rfl
    simp [spinChartProject, Bg.spinProj, hzv]
  change D.potential g V z - D.potential g V 0 = _
  simp only [SpinAuxiliary.potential, hp, spinChartPotentialAmbient]
  simp_rw [clip_eq_self hσ _ (hz _), hzero, spinChartRead_zero, spinChartClip, smul_zero,
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero, Real.log_one,
    Finset.sum_const_zero, zero_div]
  have hgauss : spinChartQuadratic H Qw 0 = 0 := by simp [spinChartQuadratic]
  change D.action q + (-Real.log (X.locTransition (fun _ => g) (fun _ => D.b) 0 q V)) +
    ((∑ x, Real.log (1 - spinNoise D.b ^ 2 * ‖spinChartProject e z x‖ ^ 2)) / 2) -
    spinChartQuadratic H Qw Z -
    (D.action (fun _ => e) +
      (-Real.log (X.locTransition (fun _ => g) (fun _ => D.b) 0 (fun _ => e) V)) + 0 -
      spinChartQuadratic H Qw 0) = _
  rw [hgauss]
  ring

end

end SigmaModel.SpinActionExpansion
