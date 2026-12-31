module

public import SigmaModel.Statements.Drift.FiniteParts
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Even radial derivatives for DriftFiniteJointLaplace, L2190–2191 and L2217

The time variable is the square of the common chart radius.
-/

public section

namespace SigmaModel.DriftFiniteJoint

private theorem power_mul_jet (f : ℝ → ℝ) (m n : ℕ) (hm : m ≤ n)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    iteratedDeriv n (fun g => g ^ m * f g) 0 =
      (n.choose m : ℝ) * m.factorial * iteratedDeriv (n - m) f 0 := by
  have hp : ContDiffAt ℝ n (fun g : ℝ => g ^ m) 0 := contDiffAt_id.pow m
  rw [iteratedDeriv_fun_mul hp (hf.contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))]
  simp_rw [iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hm'
    exact (hm' (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim

private theorem square_comp_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    deriv (fun g => f (g ^ 2)) = fun g => 2 * (g * deriv f (g ^ 2)) := by
  funext g
  have h := ((hf.differentiable (by simp) (g ^ 2)).hasDerivAt.comp g
    (hasDerivAt_pow 2 g)).deriv
  change deriv (fun g => f (g ^ 2)) g = _ at h
  rw [h]
  ring

private theorem square_comp_even_step (f : ℝ → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (n : ℕ) :
    iteratedDeriv (n + 2) (fun g => f (g ^ 2)) 0 =
      2 * (n + 1 : ℕ) * iteratedDeriv n (fun g => deriv f (g ^ 2)) 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ', square_comp_deriv f hf,
    iteratedDeriv_const_mul_field]
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv f) := hf.deriv' (n := ↑(⊤ : ℕ∞))
  have h := power_mul_jet (fun g => deriv f (g ^ 2)) 1 (n + 1) (by omega)
    (hd.comp (contDiff_id.pow 2))
  simp only [pow_one, Nat.choose_one_right, Nat.factorial_one, Nat.cast_one, mul_one,
    Nat.add_sub_cancel] at h
  rw [h]
  ring

theorem radial_jet (f : ℝ → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (j : Fin 3) :
    let k := 2 * j.val + 2
    iteratedDeriv k (fun g => g ^ 2 * f (g ^ 2)) 0 / (k.factorial : ℝ) =
      driftFiniteCoeff j.val f := by
  intro k
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun g : ℝ => f (g ^ 2)) := hf.comp (contDiff_id.pow 2)
  rw [power_mul_jet _ 2 k (by dsimp [k]; omega) hs]
  fin_cases j
  · norm_num [k, driftFiniteCoeff, iteratedDeriv_zero]
  · norm_num [k, driftFiniteCoeff, square_comp_even_step f hf 0, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.choose]
    ring
  · have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv f) := hf.deriv' (n := ↑(⊤ : ℕ∞))
    norm_num [k, driftFiniteCoeff, square_comp_even_step f hf 2,
      square_comp_even_step (deriv f) hd 0, iteratedDeriv_zero]
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    norm_num [Nat.choose]
    ring

end SigmaModel.DriftFiniteJoint
