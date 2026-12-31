module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The exponential series of a finite sum

`exp(∑ e, a e) = ∑ n, ∏ e, a e ^ n e / (n e)!`, a sum over all `n : E → ℕ` for a finite set `E`, with absolute convergence. This is "the exponential series" of the paper
at line 773, for a finite set of bonds.
-/

public section

namespace Phi44Eps.Proofs.Signs

private theorem hasSum_exp_fin : ∀ {d : ℕ} (a : Fin d → ℝ),
    HasSum (fun n : Fin d → ℕ => ∏ i, a i ^ n i / (n i).factorial) (Real.exp (∑ i, a i)) ∧
    HasSum (fun n : Fin d → ℕ => ‖∏ i, a i ^ n i / (n i).factorial‖) (Real.exp (∑ i, |a i|)) := by
  intro d
  induction d with
  | zero =>
    intro a
    let : Unique (Fin 0 → ℕ) := ⟨⟨fun _ => 0⟩, fun n => funext fun i => i.elim0⟩
    constructor <;> simp
  | succ d ih =>
    intro a
    let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)
    have h₀ (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have h₁ : HasSum (fun n : ℕ => ‖a 0 ^ n / (n.factorial : ℝ)‖) (Real.exp |a 0|) := by
      simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using h₀ |a 0|
    obtain ⟨ht, ht'⟩ := ih (fun i => a i.succ)
    let f (n : ℕ) := a 0 ^ n / (n.factorial : ℝ)
    let k (n : Fin d → ℕ) := ∏ i, a i.succ ^ n i / ((n i).factorial : ℝ)
    have hnormF : Summable (fun n => ‖f n‖) := h₁.summable
    have hnormK : Summable (fun n => ‖k n‖) := ht'.summable
    have hm : HasSum (fun p : ℕ × (Fin d → ℕ) => f p.1 * k p.2) (Real.exp (a 0) * Real.exp (∑ i : Fin d, a i.succ)) :=
      (h₀ (a 0)).mul ht (summable_mul_of_summable_norm hnormF hnormK)
    have hp : Summable (fun p : ℕ × (Fin d → ℕ) => ‖f p.1‖ * ‖k p.2‖) :=
      hnormF.mul_of_nonneg (f := fun n => ‖f n‖) (g := fun n => ‖k n‖) hnormK (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hm' : HasSum (fun p : ℕ × (Fin d → ℕ) => ‖f p.1‖ * ‖k p.2‖) (Real.exp |a 0| * Real.exp (∑ i : Fin d, |a i.succ|)) :=
      h₁.mul (f := fun n => ‖f n‖) (g := fun n => ‖k n‖) ht' hp
    constructor
    · apply e.hasSum_iff.mp
      simpa only [Function.comp_def, Fin.sum_univ_succ, Real.exp_add, Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
        f, k] using hm
    · apply e.hasSum_iff.mp
      simpa only [Function.comp_def, Fin.sum_univ_succ, Real.exp_add, Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
        norm_mul, f, k] using hm'

/-- The exponential series on a finite set of bonds, together with the sum of its absolute values. -/
theorem hasSum_exp_sum {E : Type*} [Fintype E] (a : E → ℝ) :
    HasSum (fun n : E → ℕ => ∏ i, a i ^ n i / (n i).factorial) (Real.exp (∑ i, a i)) ∧
    HasSum (fun n : E → ℕ => ‖∏ i, a i ^ n i / (n i).factorial‖) (Real.exp (∑ i, |a i|)) := by
  let e := (Fintype.equivFin E).symm
  let en := Equiv.piCongrLeft' (fun _ : E => ℕ) e.symm
  obtain ⟨h, hn⟩ := hasSum_exp_fin (a ∘ e)
  constructor
  · apply en.symm.hasSum_iff.mp
    simpa only [en, Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Function.comp_def,
      ← e.prod_comp, ← e.sum_comp] using h
  · apply en.symm.hasSum_iff.mp
    simpa only [en, Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Function.comp_def,
      ← e.prod_comp, ← e.sum_comp] using hn

end Phi44Eps.Proofs.Signs
