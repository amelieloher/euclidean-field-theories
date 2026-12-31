module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8a.StepCCont.Rows
import Phi44.Proofs.S7.Convex.Envelope

/-!
# Fitting bounds supplied by the tuned window

The weighted remainder controls the fitted Hessian matrix entrywise.
Adding the fitted mass term preserves the envelope bound. Regularity
of the energy supplies the required sixth derivative integrals.
-/

open MeasureTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs

/-- All derivative entries of order at least two of a regular energy
are integrable under the finite Gaussian reference law. -/
public theorem criticalFlow_regular_reference_integrable {b m N k : ℕ} [NeZero b] [NeZero N]
    {H : TorusField N → ℝ} (h : IsRegularEnergy H) (hk : 2 ≤ k) (ν t : ℝ)
    (xs : Fin k → TorusSite N) :
    Integrable (fun z => derivEntry k H z xs) (refLaw b m N ν t) := by
  let : IsProbabilityMeasure (refLaw b m N ν t) := by unfold refLaw; infer_instance
  let v (i : Fin k) : TorusField N := Pi.single (xs i) 1
  obtain ⟨C, hC⟩ := h.2.2.2 k hk
  have hc : Continuous (fun z => derivEntry k H z xs) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ v).continuous.comp
      (h.1.continuous_iteratedFDeriv (by simp))
  refine (integrable_const (C * ∏ i, ‖v i‖)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  exact ((iteratedFDeriv ℝ k H z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hC z) (by positivity))

/-- The window remainder and fitted mass bounds imply the smallness
condition on the fitted Hessian in Lemma 8.4. -/
public theorem criticalFlow_windowCoordB {b m N : ℕ} [NeZero b] [NeZero N]
    {t r ν q gm A B C α : ℝ} {H : TorusField N → ℝ}
    (hν : ν ∈ Icc (3 / 4 : ℝ) (5 / 4)) (hrα : r ≤ α) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hrow : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |coordF2 b m N t H ν q x y| ≤ A * gm ^ 2)
    (hq : |q| ≤ B * gm ^ 2)
    (hMass : ∀ x y, |refInvDerivT b m N ν t x y| ≤ C * Real.exp (-α * torusDist x y))
    (x y : TorusSite N) :
    |coordB b m N t H ν x y| ≤ (A + (5 / 4) * B * C) * gm ^ 2 * env r 1 ![x, y] := by
  let e := Real.exp (-r * torusDist x y)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hEnv : e ≤ env r 1 ![x, y] := stepCCont_exp_le_env r x y
  have hF : |coordF2 b m N t H ν q x y| ≤ A * gm ^ 2 * env r 1 ![x, y] := by
    have hh := (Finset.single_le_sum (f := fun z => Real.exp (r * torusDist x z) *
      |coordF2 b m N t H ν q x z|) (fun _ _ => by positivity) (Finset.mem_univ y)).trans (hrow x)
    have hh' : |coordF2 b m N t H ν q x y| ≤ A * gm ^ 2 * e := by
      rw [show e = (Real.exp (r * torusDist x y))⁻¹ by
        dsimp only [e]
        rw [neg_mul, Real.exp_neg]]
      exact (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hh)
    exact hh'.trans (mul_le_mul_of_nonneg_left hEnv (by positivity))
  have hT : |refInvDerivT b m N ν t x y| ≤ C * env r 1 ![x, y] :=
    (hMass x y).trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hrα) (Real.sqrt_nonneg _))).trans hEnv) hC)
  have hν' : |ν| ≤ (5 / 4 : ℝ) := by
    rw [abs_of_nonneg (by linarith only [hν.1])]
    exact hν.2
  have hνq : |ν * q| ≤ (5 / 4) * (B * gm ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hν' hq (abs_nonneg _) (by norm_num)
  have hEq : coordB b m N t H ν x y = coordF2 b m N t H ν q x y +
      (ν * q) * refInvDerivT b m N ν t x y := by
    simp only [coordF2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_cancel]
  rw [hEq]
  calc
    _ ≤ |coordF2 b m N t H ν q x y| + |ν * q| * |refInvDerivT b m N ν t x y| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ (A * gm ^ 2) * env r 1 ![x, y] + (5 / 4) * (B * gm ^ 2) * (C * env r 1 ![x, y]) :=
      add_le_add hF (mul_le_mul hνq hT (abs_nonneg _) ((abs_nonneg _).trans hνq))
    _ = _ := by ring

/-- A uniform fourth-derivative envelope also bounds the growing
envelope required by Lemma 8.4. -/
public theorem criticalFlow_fourthGrowth {N : ℕ} [NeZero N]
    {H : TorusField N → ℝ} {r C ε : ℝ} (hε : 0 ≤ ε) (hC : C ≤ ε)
    (h : ∀ z xs, |derivEntry 4 H z xs| ≤ C * env r 1 xs) : DerivBound r 4 H ε := by
  intro z xs
  exact (h z xs).trans ((mul_le_mul_of_nonneg_right hC (convex_env_nonneg r xs)).trans
    (mul_le_mul_of_nonneg_left (convex_env_le_growth r xs z) hε))

end Phi44.Proofs
