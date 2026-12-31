module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import YMFlow.Lib.Taylor.Taylor02

public section

namespace YMFlow.M1.Pointwise

section Slice

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

end Slice

section Bounds

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

end Bounds

section ExpLog

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedDeriv_exp' (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

theorem norm_iteratedFDeriv_exp (n : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp y‖ = Real.exp y := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp', Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos y)]

/-- Bound for the derivatives of `exp(-γ f)` at a point. -/
theorem norm_iteratedFDeriv_exp_comp_le {f : E → ℝ} {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    {γ D : ℝ} (hγ : 0 ≤ γ) (hD : ∀ i, 1 ≤ i → i ≤ n → γ * ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun y => Real.exp (-(γ * f y))) x‖ ≤
      n.factorial * Real.exp (-(γ * f x)) * D ^ n := by
  have hu : ContDiffAt ℝ n (fun y => -(γ * f y)) x := (hf.const_smul γ).neg
  have key := Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed (g := Real.exp) (f := fun y => -(γ * f y)) (n := n)
    (x := x) (C := Real.exp (-(γ * f x))) (D := D) Real.contDiff_exp.contDiffAt hu
    (fun i _ => (norm_iteratedFDeriv_exp i _).le) (fun i hi1 hi2 => ?_)
  · exact key
  · have e : (fun y => -(γ * f y)) = fun y => (-γ) • f y := by funext y; simp
    have h := iteratedFDeriv_const_smul_apply (a := -γ) (hf.of_le (by exact_mod_cast hi2))
    rw [e, show (fun y => (-γ) • f y) = (-γ) • f from rfl, h, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg hγ]
    exact hD i hi1 hi2

/-- Bound for the derivatives of `log f` at a point where `f = 1`. -/
theorem norm_iteratedFDeriv_log_comp_le {f : E → ℝ} {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (h1 : f x = 1) {D : ℝ} (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun y => Real.log (f y)) x‖ ≤
      n.factorial * (∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i Real.log 1‖) * D ^ n := by
  have hg : ContDiffAt ℝ n Real.log (f x) := by
    rw [h1]; exact Real.contDiffAt_log.2 one_ne_zero
  exact Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed (g := Real.log) hg hf (fun i hi => by
    rw [h1]
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i Real.log 1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))) hD

end ExpLog

section Meas

open scoped ContDiff

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {Z : Type*} [MeasurableSpace Z] {P : MeasureTheory.Measure Z}

theorem aestronglyMeasurable_iteratedFDeriv_slice {g : E × Y → ℝ} (hg : ContDiff ℝ ∞ g) (κ : Z → Y)
    (hκ : MeasureTheory.AEStronglyMeasurable κ P) (n : ℕ) (a : E) :
    MeasureTheory.AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun x => g (x, κ z)) a) P := by
  simp_rw [Lib.Taylor.iteratedFDeriv_fst_slice hg]
  have hc : Continuous fun y : Y => (iteratedFDeriv ℝ n g (a, y)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inl ℝ E Y) := by
    have h1 : Continuous fun y : Y => iteratedFDeriv ℝ n g (a, y) :=
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp (by fun_prop)
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ E Y)).continuous.comp h1
  exact hc.comp_aestronglyMeasurable hκ

end Meas

end YMFlow.M1.Pointwise
