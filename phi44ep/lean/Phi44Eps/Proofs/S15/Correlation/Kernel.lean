module

public import Phi44Eps.Defs.Core.Ferromagnet
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Statements.S5.KernelStatements
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The kernel `e^{-λt} e^{-tA}` on the torus

Paper `paper/phi44eps.tex`, e.vol.tangent (line 5743): on the torus the matrix `e^{-t(A+λ)}` has the entries `e^{-λt} F_t(-Δ)(x,y)` with `F_t(s) = e^{-t s^{α/2}}`. It is stated as the solution of
`K(t) = 1 + ∫₀ᵗ J K(s) ds` with `J = -(A + λ)`, which is what the comparison of linear equations uses.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs.Correlation

variable {n : ℕ} [NeZero n]

theorem torusKineticKernel_even (n : ℕ) [NeZero n] (ε : ℝ) (x : TorusSite n) : torusKineticKernel n ε (-x) = torusKineticKernel n ε x :=
  (torusFourier n).2.2.2.2.2.1 _ x

/-- The matrix `e^{-λt} e^{-tA}` on the torus. -/
@[expose] noncomputable def massiveKernel (n : ℕ) [NeZero n] (ε lam t : ℝ) : Matrix (TorusSite n) (TorusSite n) ℝ :=
  fun x y => Real.exp (-lam * t) * torusLaplaceKernel n (fun s => Real.exp (-t * s ^ (alphaExp ε / 2))) (x - y)

theorem massiveKernel_symm (ε lam t : ℝ) (x y : TorusSite n) : massiveKernel n ε lam t x y = massiveKernel n ε lam t y x := by
  rw [massiveKernel, massiveKernel, ← neg_sub y x, (torusFourier n).2.2.2.2.2.1]

/-- The rows have the sum `e^{-λt}`. -/
theorem sum_massiveKernel {ε : ℝ} (hε : 0 ≤ ε) (lam t : ℝ) (y : TorusSite n) : ∑ x, massiveKernel n ε lam t x y = Real.exp (-lam * t) := by
  have hα : alphaExp ε / 2 ≠ 0 := by unfold alphaExp; positivity
  simp only [massiveKernel, ← Finset.mul_sum]
  have h := (Equiv.subRight y).sum_comp fun z => torusLaplaceKernel n (fun s => Real.exp (-t * s ^ (alphaExp ε / 2))) z
  simp only [Equiv.subRight_apply] at h
  rw [h, (torusFourier n).2.2.2.2.2.2.1,
    Real.zero_rpow hα, mul_zero, Real.exp_zero, mul_one]

private theorem laplace_one (x : TorusSite n) : torusLaplaceKernel n (fun _ => 1) x = if x = 0 then 1 else 0 := by
  have h := Fourier.torusLaplaceKernel_eq_sum_char (fun _ => 1) x
  have hN : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [Complex.ofReal_one, one_mul, Fourier.sum_torusChar] at h
  split_ifs at h ⊢
  · rw [← mul_pow, inv_mul_cancel₀ hN, one_pow] at h
    exact_mod_cast h
  · rw [mul_zero] at h
    exact_mod_cast h

theorem continuous_massiveKernel (ε lam : ℝ) : Continuous (massiveKernel n ε lam) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [massiveKernel, torusLaplaceKernel]
  fun_prop

/-- `∂ₜ K = -(A + λ) K`. -/
private theorem hasDerivAt_massiveKernel (ε lam t : ℝ) (x y : TorusSite n) :
    HasDerivAt (fun s => massiveKernel n ε lam s x y) ((torusMatrix n ε lam 0 * massiveKernel n ε lam t) x y) t := by
  have hk : HasDerivAt (fun r => torusLaplaceKernel n (fun s => Real.exp (-r * s ^ (alphaExp ε / 2))) (x - y))
      (-torusLaplaceKernel n (fun s => s ^ (alphaExp ε / 2) * Real.exp (-t * s ^ (alphaExp ε / 2))) (x - y)) t := by
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun (k : TorusSite n) _ =>
      (((hasDerivAt_id t).neg.mul_const (lapSymbol (torusMomentum k) ^ (alphaExp ε / 2))).exp).mul_const
        (Real.cos (momentumDot (torusMomentum k) (torusRep (x - y))))).const_mul ((n : ℝ)⁻¹ ^ 3)
    refine h.congr_deriv ?_
    rw [torusLaplaceKernel, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.neg_apply, id]
    ring
  have he : HasDerivAt (fun r => Real.exp (-lam * r)) (Real.exp (-lam * t) * -lam) t := by
    simpa using ((hasDerivAt_id t).const_mul (-lam)).exp
  refine (he.mul hk).congr_deriv ?_
  have hconv := (torusFourier n).2.2.2.2.1 (fun s => s ^ (alphaExp ε / 2)) (fun s => Real.exp (-t * s ^ (alphaExp ε / 2))) (x - y)
  rw [← hconv, Matrix.mul_apply, ← (Equiv.subRight y).sum_comp fun z => torusLaplaceKernel n (fun s => s ^ (alphaExp ε / 2)) (x - y - z) *
    torusLaplaceKernel n (fun s => Real.exp (-t * s ^ (alphaExp ε / 2))) z]
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]
  have hterm (z : TorusSite n) : torusMatrix n ε lam 0 x z * massiveKernel n ε lam t z y =
      -(Real.exp (-lam * t) * (torusLaplaceKernel n (fun s => s ^ (alphaExp ε / 2)) (x - z) * torusLaplaceKernel n (fun s => Real.exp (-t * s ^ (alphaExp ε / 2))) (z - y))) +
        if x = z then -(lam * massiveKernel n ε lam t z y) else 0 := by
    simp only [torusMatrix, torusKineticKernel, Pi.zero_apply, add_zero]
    split_ifs <;> simp only [massiveKernel] <;> ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [massiveKernel]
  ring

/-- `K(t) = 1 - ∫₀ᵗ (A + λ) K(s) ds`. -/
theorem massiveKernel_eq (ε lam : ℝ) (t : ℝ≥0) (x y : TorusSite n) :
    massiveKernel n ε lam t x y = (1 : Matrix (TorusSite n) (TorusSite n) ℝ) x y +
      ∫ s in (0 : ℝ)..t, (torusMatrix n ε lam 0 * massiveKernel n ε lam (s.toNNReal : ℝ)) x y := by
  have hc : Continuous fun s : ℝ => (torusMatrix n ε lam 0 * massiveKernel n ε lam s) x y :=
    (continuous_const.matrix_mul (continuous_massiveKernel ε lam)).matrix_elem x y
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_massiveKernel ε lam s x y) (hc.intervalIntegrable 0 t)
  have h0 : massiveKernel n ε lam 0 x y = (1 : Matrix (TorusSite n) (TorusSite n) ℝ) x y := by
    simp only [massiveKernel, neg_zero, zero_mul, mul_zero, Real.exp_zero, one_mul, laplace_one, sub_eq_zero, Matrix.one_apply]
  have hcongr : ∫ s in (0 : ℝ)..t, (torusMatrix n ε lam 0 * massiveKernel n ε lam (s.toNNReal : ℝ)) x y =
      ∫ s in (0 : ℝ)..t, (torusMatrix n ε lam 0 * massiveKernel n ε lam s) x y := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
    simp only [Real.coe_toNNReal s hs.1]
  rw [hcongr, h, h0]
  ring

/-- The matrix `-(A + λ)` of the torus is ferromagnetic. -/
theorem isFerromagnetic_torusMatrix {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) : IsFerromagnetic (torusMatrix n ε lam 0) := by
  have h := ((interactionIncreases ε hε lam).2.2 n).1 ⊤ ENNReal.zero_lt_top
  have e : torusCutInteraction n ε lam ⊤ = torusMatrix n ε lam 0 := by
    simp [torusCutInteraction, torusCutKernelTop]
  rwa [e] at h

end Phi44Eps.Proofs.Correlation
