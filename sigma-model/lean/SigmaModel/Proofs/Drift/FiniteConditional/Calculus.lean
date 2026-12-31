module

public import SigmaModel.Statements.Drift.FiniteParts
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # DriftFiniteConditional, L2250–2263. Arithmetic of the first two time coefficients. -/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

theorem coeff_one (f : ℝ → ℝ) : driftFiniteCoeff 1 f = deriv f 0 := by
  simp [driftFiniteCoeff, iteratedDeriv_one]

theorem coeff_two (f : ℝ → ℝ) : driftFiniteCoeff 2 f = deriv (deriv f) 0 / 2 := by
  simp [driftFiniteCoeff, iteratedDeriv_succ (n := 1), iteratedDeriv_one]

theorem coeff_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) (j : ℕ) :
    driftFiniteCoeff j f = driftFiniteCoeff j g := by
  rw [driftFiniteCoeff, driftFiniteCoeff, h.iteratedDeriv_eq]

theorem coeff_add {f g : ℝ → ℝ} {j : ℕ}
    (hf : ContDiffAt ℝ j f 0) (hg : ContDiffAt ℝ j g 0) :
    driftFiniteCoeff j (fun t => f t + g t) =
      driftFiniteCoeff j f + driftFiniteCoeff j g := by
  simp only [driftFiniteCoeff, iteratedDeriv_fun_add hf hg, add_div]

theorem coeff_sub {f g : ℝ → ℝ} {j : ℕ}
    (hf : ContDiffAt ℝ j f 0) (hg : ContDiffAt ℝ j g 0) :
    driftFiniteCoeff j (fun t => f t - g t) =
      driftFiniteCoeff j f - driftFiniteCoeff j g := by
  simp only [driftFiniteCoeff, iteratedDeriv_fun_sub hf hg, sub_div]

theorem coeff_neg (f : ℝ → ℝ) (j : ℕ) :
    driftFiniteCoeff j (fun t => -f t) = -driftFiniteCoeff j f := by
  simp [driftFiniteCoeff, neg_div]

theorem coeff_const (c : ℝ) {j : ℕ} (hj : j ≠ 0) :
    driftFiniteCoeff j (fun _ : ℝ => c) = 0 := by
  simp [driftFiniteCoeff, iteratedDeriv_const, hj]

theorem coeff_mul_one {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f 0)
    (hg : ContDiffAt ℝ 1 g 0) :
    driftFiniteCoeff 1 (fun t => f t * g t) =
      f 0 * driftFiniteCoeff 1 g + driftFiniteCoeff 1 f * g 0 := by
  rw [coeff_one, deriv_fun_mul hf.differentiableAt_one hg.differentiableAt_one]
  simp only [coeff_one]
  ring

theorem coeff_mul_two {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    driftFiniteCoeff 2 (fun t => f t * g t) =
      f 0 * driftFiniteCoeff 2 g + driftFiniteCoeff 1 f * driftFiniteCoeff 1 g +
        driftFiniteCoeff 2 f * g 0 := by
  simp only [driftFiniteCoeff, iteratedDeriv_fun_mul hf hg]
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero]
  ring

theorem coeff_time (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f 0) :
    driftFiniteCoeff 1 (fun t => t * f t) = f 0 ∧
      driftFiniteCoeff 2 (fun t => t * f t) = driftFiniteCoeff 1 f := by
  constructor
  · rw [coeff_mul_one (f := fun t : ℝ => t) contDiffAt_id (hf.of_le (by norm_num))]
    norm_num [driftFiniteCoeff, iteratedDeriv_fun_id]
  · rw [coeff_mul_two (f := fun t : ℝ => t) contDiffAt_id hf]
    norm_num [driftFiniteCoeff, iteratedDeriv_fun_id]

theorem coeff_time_sq (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f 0) :
    driftFiniteCoeff 1 (fun t => t ^ 2 * f t) = 0 ∧
      driftFiniteCoeff 2 (fun t => t ^ 2 * f t) = f 0 := by
  constructor
  · rw [coeff_mul_one (f := fun t : ℝ => t ^ 2) (contDiffAt_id.pow 2) (hf.of_le (by norm_num))]
    norm_num [driftFiniteCoeff, iteratedDeriv_fun_pow_zero]
  · rw [coeff_mul_two (f := fun t : ℝ => t ^ 2) (contDiffAt_id.pow 2) hf]
    norm_num [driftFiniteCoeff, iteratedDeriv_fun_pow_zero]

theorem coeff_exp {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    driftFiniteCoeff 1 (fun t => Real.exp (f t)) =
      Real.exp (f 0) * driftFiniteCoeff 1 f ∧
    driftFiniteCoeff 2 (fun t => Real.exp (f t)) =
      Real.exp (f 0) * (driftFiniteCoeff 2 f + (driftFiniteCoeff 1 f) ^ 2 / 2) := by
  have hd := hf.differentiableAt (by norm_num)
  have hd' := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have he : deriv (fun t => Real.exp (f t)) =ᶠ[𝓝 0] fun t => Real.exp (f t) * deriv f t := by
    filter_upwards [hf.eventually (by norm_num)] with t ht
    exact deriv_exp (ht.differentiableAt (by norm_num))
  constructor
  · simp only [coeff_one, deriv_exp hd]
  · simp only [coeff_two, coeff_one, he.deriv_eq, deriv_fun_mul hd.exp hd', deriv_exp hd]
    ring

theorem coeff_action {q a b : ℝ → ℝ}
    (hq : ContDiffAt ℝ 2 q 0) (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) :
    let f := fun t => q t + t * a t + t ^ 2 * b t
    driftFiniteCoeff 1 f = driftFiniteCoeff 1 q + a 0 ∧
    driftFiniteCoeff 2 f = driftFiniteCoeff 2 q + driftFiniteCoeff 1 a + b 0 := by
  dsimp only
  have hta : ContDiffAt ℝ 2 (fun t => t * a t) 0 := contDiffAt_id.mul ha
  have htb : ContDiffAt ℝ 2 (fun t => t ^ 2 * b t) 0 := (contDiffAt_id.pow 2).mul hb
  constructor
  · rw [coeff_add (j := 1) ((hq.add hta).of_le (by norm_num)) (htb.of_le (by norm_num)),
      coeff_add (j := 1) (hq.of_le (by norm_num)) (hta.of_le (by norm_num)),
      (coeff_time a ha).1, (coeff_time_sq b hb).1, add_zero]
  · rw [coeff_add (hq.add hta) htb, coeff_add hq hta,
      (coeff_time a ha).2, (coeff_time_sq b hb).2]

/-- Replacing the exponential of the last two action terms by its quadratic
Taylor polynomial preserves the first two coefficients. -/
theorem truncated_coeff {q a b : ℝ → ℝ}
    (hq : ContDiffAt ℝ 2 q 0) (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0)
    (h0 : q 0 = 0) :
    let f := fun t => q t + t * a t + t ^ 2 * b t
    let g := fun t => Real.exp (-q t) * (1 - t * a t + t ^ 2 * (a t ^ 2 / 2 - b t))
    driftFiniteCoeff 1 g = -driftFiniteCoeff 1 f ∧
    driftFiniteCoeff 2 g = (driftFiniteCoeff 1 f) ^ 2 / 2 - driftFiniteCoeff 2 f := by
  dsimp only
  have hta : ContDiffAt ℝ 2 (fun t => t * a t) 0 := contDiffAt_id.mul ha
  have hB := ((ha.pow 2).div_const 2).sub hb
  have htB : ContDiffAt ℝ 2 (fun t => t ^ 2 * (a t ^ 2 / 2 - b t)) 0 :=
    (contDiffAt_id.pow 2).mul hB
  have hA := (contDiffAt_const (c := (1 : ℝ))).sub hta
  have hP := hA.add htB
  have hE := hq.neg.exp
  have h₁ := (coeff_exp hq.neg).1
  have h₂ := (coeff_exp hq.neg).2
  simp only [h0, neg_zero, Real.exp_zero, one_mul, coeff_neg] at h₁ h₂
  have hp₁ : driftFiniteCoeff 1
      (fun t => 1 - t * a t + t ^ 2 * (a t ^ 2 / 2 - b t)) = -a 0 := by
    rw [coeff_add (j := 1) (hA.of_le (by norm_num)) (htB.of_le (by norm_num)),
      coeff_sub (j := 1) contDiffAt_const (hta.of_le (by norm_num)),
      coeff_const 1 (by decide), (coeff_time a ha).1, (coeff_time_sq _ hB).1]
    ring
  have hp₂ : driftFiniteCoeff 2
      (fun t => 1 - t * a t + t ^ 2 * (a t ^ 2 / 2 - b t)) =
      -(driftFiniteCoeff 1 a) + a 0 ^ 2 / 2 - b 0 := by
    rw [coeff_add hA htB, coeff_sub contDiffAt_const hta,
      coeff_const 1 (by decide), (coeff_time a ha).2, (coeff_time_sq _ hB).2]
    ring
  obtain ⟨hf₁, hf₂⟩ := coeff_action hq ha hb
  constructor
  · rw [coeff_mul_one (hE.of_le (by norm_num)) (hP.of_le (by norm_num)), hp₁, h₁, hf₁]
    simp [h0]
  · rw [coeff_mul_two hE hP, hp₁, hp₂, h₁, h₂, hf₁, hf₂]
    simp only [h0, neg_zero, Real.exp_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
      sub_zero, one_mul]
    ring

end

end SigmaModel.DriftFiniteConditionalAux
