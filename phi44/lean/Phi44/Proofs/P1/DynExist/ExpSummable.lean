module

public import Phi44.Defs.P1.LatticeOps
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Summability of the weights `e^{-|x|}` on `ℤ⁴`
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44.Proofs.DynExist

private theorem summable_prod_pi' {g : ℤ → ℝ} (hg : Summable g) (hg0 : ∀ m, 0 ≤ g m) :
    ∀ n : ℕ, Summable fun z : Fin n → ℤ => ∏ k, g (z k) := by
  intro n
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have := (hg.mul_of_nonneg ih hg0 (fun z => Finset.prod_nonneg fun k _ => hg0 _))
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).summable_iff]
    convert this using 1
    funext p
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private theorem summable_exp_abs : Summable fun m : ℤ => Real.exp (-(1 / 4) * |(m : ℝ)|) := by
  have h1 : Summable fun n : ℕ => Real.exp (-(1 / 4) * (n : ℝ)) := by
    have := Real.summable_exp_nat_mul_iff.mpr (show (-(1 / 4) : ℝ) < 0 by norm_num)
    exact this.congr fun n => by rw [mul_comm]
  exact Summable.of_nat_of_neg (f := fun m : ℤ => Real.exp (-(1 / 4) * |(m : ℝ)|))
    (by simpa using h1) (by simpa using h1)

private theorem abs_coord_le_siteNorm (z : Site) (i : Fin 4) : |((z i : ℤ) : ℝ)| ≤ siteNorm z := by
  unfold siteNorm
  rw [Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq_abs]
  exact Finset.single_le_sum (f := fun j => ((z j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem summable_exp_siteNorm : Summable fun z : Site => Real.exp (-siteNorm z) := by
  have h := summable_prod_pi' summable_exp_abs (fun m => (Real.exp_pos _).le) 4
  refine h.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun z => ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have h4 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => abs_coord_le_siteNorm z i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h4
  rw [← Finset.mul_sum]
  linarith

end Phi44.Proofs.DynExist
