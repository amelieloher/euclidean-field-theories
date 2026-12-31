module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Differential energy inequality (P2:L2566–2569)
-/

public section

namespace SigmaModel

open Finset
open scoped BigOperators

theorem PropagatorEnergy.decay {I : Type*} [Fintype I] (u : ℝ → I → ℝ)
    (q : ℝ → I → ℝ) (γ s t : ℝ) (hst : s ≤ t)
    (hd : ∀ r i, HasDerivAt (fun r => u r i) (q r i) r)
    (hq : ∀ r, 2 * (∑ i, u r i * q r i) ≤ -γ * ∑ i, u r i ^ 2) :
    (∑ i, u t i ^ 2) ≤ Real.exp (-γ * (t-s)) * ∑ i, u s i ^ 2 := by
  let E := fun r => ∑ i, u r i ^ 2
  have hE (r : ℝ) : HasDerivAt E (2 * ∑ i, u r i * q r i) r := by
    convert HasDerivAt.fun_sum (u := (univ : Finset I))
      (fun i _ => (hd r i).pow 2) using 1
    simp only [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  have hh (r : ℝ) : HasDerivAt (fun r => Real.exp (γ * (r-s)) * E r)
      (Real.exp (γ * (r-s)) * (γ * E r + 2 * ∑ i, u r i * q r i)) r := by
    convert (((hasDerivAt_const r γ).mul ((hasDerivAt_id r).sub_const s)).exp.mul
      (hE r)) using 1
    · funext r
      simp only [id_eq, Pi.mul_apply]
    · simp only [id_eq, Pi.mul_apply]
      ring
  have ha : AntitoneOn (fun r => Real.exp (γ * (r-s)) * E r) Set.univ := by
    apply antitoneOn_of_deriv_nonpos convex_univ
    · exact (continuous_iff_continuousAt.mpr fun r => (hh r).continuousAt).continuousOn
    · intro r hr
      exact (hh r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hh r).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      dsimp [E]
      linarith [hq r]
  have hm := ha (Set.mem_univ s) (Set.mem_univ t) hst
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hm
  calc
    E t = Real.exp (-γ * (t-s)) * (Real.exp (γ * (t-s)) * E t) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ Real.exp (-γ * (t-s)) * E s :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le

end SigmaModel
