module

public import Phi44.Proofs.S8b.Tangent.Chart
public import Phi44.Proofs.S7.Convex.Geometry
public import Phi44.Proofs.S8b.Tangent.TotalDerivatives
import Phi44.Proofs.S8a.Fit.Envelopes
import Phi44.Proofs.S8b.Zstep.Implicit
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Tactic.Linarith

/-! The derivative of the fitted mass equation at zero defect.
Only the averaged Hessian terms contribute to the error. -/

namespace Phi44.Proofs

open Filter Set Fit
open scoped Matrix Topology ContDiff

/-- At zero defect, the numerator of the fitted mass has derivative
minus the precision derivative total, up to the fourth-jet errors. -/
public theorem tangent_terminal_derivative
    {b m N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b)
    {t ν ϱ gm C T E d : ℝ} {H : TorusField N → ℝ} {V : ℝ → ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hν : 0 < ν)
    (hϱ : 0 < ϱ) (hgm : 0 ≤ gm) (hgm₁ : gm ≤ 1)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hE : 0 ≤ E) (hd : 1 / 2 ≤ d)
    (hV₀ : V t = ν)
    (hV : ∀ P, HasDerivAt (fun s => coordPsi b m N s H ν) P t →
      HasDerivAt V (-P / d) t)
    (hA : DifferentiableAt ℝ (fun p : ℝ × ℝ => matrixTotal
      (refAvgHessian b m N p.2 p.1 H)) (t, ν))
    (hzero : matrixTotal (coordB b m N t H ν) = 0)
    (htot : matrixTotal (refInvDerivT b m N ν t) = tangentD b m t ^ 2)
    (hmoment : |secondMoment (refInvDerivT b m N ν t)| ≤ T)
    (hkernel : ∀ x y, DifferentiableAt ℝ (fun s => refInvDerivT b m N ν s x y) t)
    (hmass : ∀ x y, ∃ D, HasDerivAt (fun s => refAvgHessian b m N ν s H x y) D t ∧
      |D| ≤ C * gm * env ϱ 1 ![x,y])
    (hfit : ∀ x y, ∃ D, HasDerivAt (fun v => refAvgHessian b m N v t H x y) D ν ∧
      |D| ≤ E * gm * env ϱ 1 ![x,y]) :
    let B := (convexExpMass (ϱ / 2)) ^ 2
    let S := convexExpMass (ϱ / 2) * ((4 / ϱ) ^ 2 * convexExpMass (ϱ / 4))
    ∃ D : ℝ, HasDerivAt (fun s => matrixTotal (refAvgHessian b m N (V s) s H) -
      s * tangentD b m s) D t ∧
      |D + tangentD b m t ^ 2| ≤ (C * B + 2 * (C * S + 9 * T * (C * B)) * (E * B)) * gm := by
  intro B S
  let Dt := Matrix.of fun x y => deriv (fun s => refAvgHessian b m N ν s H x y) t
  let Dv := Matrix.of fun x y => deriv (fun v => refAvgHessian b m N v t H x y) ν
  have htD (x y : TorusSite N) :
      HasDerivAt (fun s => refAvgHessian b m N ν s H x y) (Dt x y) t ∧
      |Dt x y| ≤ C * gm * env ϱ 1 ![x,y] := by
    obtain ⟨_, h, hh⟩ := hmass x y
    simpa only [Dt, Matrix.of_apply, h.deriv] using And.intro h hh
  have hvD (x y : TorusSite N) :
      HasDerivAt (fun v => refAvgHessian b m N v t H x y) (Dv x y) ν ∧
      |Dv x y| ≤ E * gm * env ϱ 1 ![x,y] := by
    obtain ⟨_, h, hh⟩ := hfit x y
    simpa only [Dv, Matrix.of_apply, h.deriv] using And.intro h hh
  have hτ := tau_mem_Icc hb m
  have hδ : 0 < 1 + t * tau b m := by linarith only [mul_nonneg ht.1.le hτ.1]
  have hδ₁ : 1 + t * tau b m ≤ 3 := by
    linarith only [mul_le_mul ht.2 hτ.2 hτ.1 (by norm_num : (0 : ℝ) ≤ 1)]
  have hq : 0 < tangentD b m t ^ 2 := pow_pos (inv_pos.mpr hδ) 2
  have hqinv : (tangentD b m t ^ 2)⁻¹ ≤ 9 := by
    unfold tangentD
    rw [← inv_pow, inv_inv]
    exact (pow_le_pow_left₀ hδ.le hδ₁ 2).trans_eq (by norm_num)
  let P := shapeDefect b m N ν t Dt
  have hP' : HasDerivAt (fun s => coordPsi b m N s H ν) P t :=
    tangent_shape_mass_derivative hν ht.1 (fun x y => (htD x y).1) hkernel hzero (htot ▸ hq.ne')
  have htB : |matrixTotal Dt| ≤ C * gm * B :=
    total_bound hϱ (mul_nonneg hC hgm) fun x y => (htD x y).2
  have htS : |secondMoment Dt| ≤ C * gm * S :=
    moment_bound hϱ (mul_nonneg hC hgm) fun x y => (htD x y).2
  have hvB : |matrixTotal Dv| ≤ E * gm * B :=
    total_bound hϱ (mul_nonneg hE hgm) fun x y => (hvD x y).2
  have hP : |P| ≤ (C * S + 9 * T * (C * B)) * gm := by
    unfold P shapeDefect
    rw [htot]
    refine (abs_sub ..).trans ?_
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hq.le)]
    have hh := mul_le_mul htB hmoment (abs_nonneg _) ((abs_nonneg _).trans htB)
    exact (add_le_add htS (mul_le_mul hh hqinv (inv_nonneg.mpr hq.le)
      (mul_nonneg ((abs_nonneg _).trans htB) hT))).trans_eq (by ring)
  have hd₀ : 0 < d := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hd
  have hVbound : |-P / d| ≤ 2 * (C * S + 9 * T * (C * B)) * gm := by
    rw [abs_div, abs_neg, abs_of_pos hd₀, div_le_iff₀ hd₀]
    calc
      _ ≤ _ := hP
      _ ≤ _ := by
        have hn := (abs_nonneg _).trans hP
        nlinarith only [mul_le_mul_of_nonneg_right hd hn]
  have hAd : HasDerivAt (fun s => matrixTotal (refAvgHessian b m N (V s) s H))
      (matrixTotal Dt + matrixTotal Dv * (-P / d)) t := by
    apply zstep_hasDerivAt_graph (F := fun p => matrixTotal (refAvgHessian b m N p.2 p.1 H))
    · rwa [hV₀]
    · exact hV P hP'
    · simpa only [hV₀] using tangent_average_total_deriv (fun x y => (htD x y).1)
    · rw [hV₀]
      exact tangent_average_total_deriv (fun x y => (hvD x y).1)
  refine ⟨_, hAd.sub (tangent_total_reference_deriv hδ.ne'), ?_⟩
  change |matrixTotal Dt + matrixTotal Dv * (-P / d) - tangentD b m t ^ 2 +
    tangentD b m t ^ 2| ≤ _
  rw [sub_add_cancel]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have hh := mul_le_mul hvB hVbound (abs_nonneg _) ((abs_nonneg _).trans hvB)
  have hg_sq : gm ^ 2 ≤ gm := by nlinarith only [mul_nonneg hgm (sub_nonneg.mpr hgm₁)]
  have hh' : 0 ≤ (2 * (C * S + 9 * T * (C * B)) * (E * B)) := by
    have hB : 0 ≤ B := sq_nonneg _
    have hS : 0 ≤ S := mul_nonneg (convexExpMass_pos (by positivity : 0 < ϱ / 2)).le
      (mul_nonneg (sq_nonneg _) (convexExpMass_pos (by positivity : 0 < ϱ / 4)).le)
    positivity
  calc
    _ ≤ C * gm * B + (E * gm * B) * (2 * (C * S + 9 * T * (C * B)) * gm) :=
      add_le_add htB hh
    _ = C * B * gm + (2 * (C * S + 9 * T * (C * B)) * (E * B)) * gm ^ 2 := by ring
    _ ≤ C * B * gm + (2 * (C * S + 9 * T * (C * B)) * (E * B)) * gm :=
      add_le_add_right (mul_le_mul_of_nonneg_left hg_sq hh') _
    _ = _ := by ring

end Phi44.Proofs
