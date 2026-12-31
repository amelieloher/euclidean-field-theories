module

public import Phi44Eps.Statements.S5.CriticalStatements
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.ReflectionPositivity.Lattice
import Phi44Eps.Proofs.Foundations.ReflectionPositivity.Symbol
import Phi44Eps.Proofs.Foundations.ReflectionPositivity.Torus
import Phi44Eps.Proofs.S5.KernelRP.Resolvent
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

/-!
# Reflection positivity of the kernels of `-A`

`paper/phi44eps.tex`, lines 1066–1071 and 1095. `kernelReflectionPositive`: on `ℤ³`, the quadratic form of `-A(x,ϑy)` is the integral of those of the resolvents. `torusKernelReflectionPositive`: the same on the torus. There
the integral formula is taken from the formula `x^p = c_p ∫₀^∞ s^p (s⁻¹ - (s+x)⁻¹) ds` for one number `x ≥ 0`, summed over the momenta; the term with `s⁻¹` is a multiple of `δ₀`, and the form contains no entry of the diagonal.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs

namespace KernelRP

private theorem half_alphaExp_mem {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : alphaExp ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hε
  unfold alphaExp
  constructor <;> linarith

variable {N : ℕ} [NeZero N]

/-- The kernel of the identity on the torus vanishes off the diagonal. -/
private theorem torusLaplaceKernel_const {x : TorusSite N} (hx : x ≠ 0) (c : ℝ) : torusLaplaceKernel N (fun _ => c) x = 0 := by
  apply Complex.ofReal_injective
  rw [Fourier.torusLaplaceKernel_eq_sum_char, ← mul_sum, Fourier.sum_torusChar, ite_eq_right hx, mul_zero, mul_zero, Complex.ofReal_zero]

/-- `-A` on the torus, off the diagonal, as an integral of resolvents. -/
private theorem torus_resolvent {ε : ℝ} (hβ : alphaExp ε / 2 ∈ Set.Ioo (0 : ℝ) 1) {x : TorusSite N} (hx : x ≠ 0) :
    IntegrableOn (fun s : ℝ => s ^ (alphaExp ε / 2) * torusLaplaceKernel N (fun u => (u + s)⁻¹) x) (Set.Ioi 0) ∧
    -torusKineticKernel N ε x = (∫ s in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (alphaExp ε / 2) s 1)⁻¹ *
      ∫ s in Set.Ioi (0 : ℝ), s ^ (alphaExp ε / 2) * torusLaplaceKernel N (fun u => (u + s)⁻¹) x := by
  set β := alphaExp ε / 2 with hβdef
  have hω (k : TorusSite N) : 0 ≤ lapSymbol (torusMomentum k) := ResolventReflection.lapSymbol_nonneg _
  have hterm (k : TorusSite N) := (Real.integrableOn_rpowIntegrand₀₁_Ioi hβ (hω k)).mul_const (Real.cos (momentumDot (torusMomentum k) (torusRep x)))
  -- the integrand, summed over the momenta
  have hsum (s : ℝ) : (N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, Real.rpowIntegrand₀₁ β s (lapSymbol (torusMomentum k)) *
      Real.cos (momentumDot (torusMomentum k) (torusRep x)) = -(s ^ β * torusLaplaceKernel N (fun u => (u + s)⁻¹) x) := by
    have h0 := torusLaplaceKernel_const hx (s ^ β * s⁻¹)
    rw [torusLaplaceKernel] at h0 ⊢
    simp_rw [Real.rpowIntegrand₀₁, mul_sub, sub_mul, sum_sub_distrib]
    rw [mul_sub, h0, zero_sub, mul_left_comm (s ^ β)]
    simp_rw [mul_assoc, ← mul_sum, add_comm s]
  have hint : IntegrableOn (fun s : ℝ => -(s ^ β * torusLaplaceKernel N (fun u => (u + s)⁻¹) x)) (Set.Ioi 0) := by
    simp_rw [← hsum]
    exact (integrable_finsetSum _ fun k _ => hterm k).const_mul _
  refine ⟨hint.neg.congr (.of_forall fun s => neg_neg _), ?_⟩
  have hval : ∫ s in Set.Ioi (0 : ℝ), -(s ^ β * torusLaplaceKernel N (fun u => (u + s)⁻¹) x) =
      (∫ s in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ β s 1) * torusKineticKernel N ε x := by
    simp_rw [← hsum]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hterm k, torusKineticKernel, torusLaplaceKernel, mul_left_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hβ (hω k)]
    ring
  rw [integral_neg] at hval
  have hc := Real.integral_rpowIntegrand₀₁_one_pos hβ
  rw [eq_inv_mul_iff_mul_eq₀ hc.ne', mul_neg, ← hval, neg_neg]

/-- In the half `0 < v < N/2 + k` of `ℤ/N`, no two points are exchanged by `v ↦ k - v`. -/
private theorem half_ne (hN : Even N) {k : Fin 2} {u v : ZMod N} (hu : 0 < u.val ∧ u.val < N / 2 + (k : ℕ))
    (hv : 0 < v.val ∧ v.val < N / 2 + (k : ℕ)) : u ≠ ((k : ℕ) : ZMod N) - v := by
  obtain ⟨M, hM⟩ := hN
  intro h
  have h1 : ((u.val + v.val : ℕ) : ZMod N) = ((k : ℕ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h, sub_add_cancel]
  have hk : (k : ℕ) ≤ 1 := by omega
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  rw [Nat.mod_eq_of_lt (a := (k : ℕ)) (by omega)] at h2
  obtain h3 | h3 : u.val + v.val < N ∨ u.val + v.val = N := by omega
  · rw [Nat.mod_eq_of_lt h3] at h2
    omega
  · rw [h3, Nat.mod_self] at h2
    omega

end KernelRP

open KernelRP

/-- **The kernel of `-A` is reflection positive** (`Phi44Eps.KernelReflectionPositive.Stmt`, line 1071). -/
theorem kernelReflectionPositive : Phi44Eps.KernelReflectionPositive.Stmt := by
  intro ε hε P S a ha
  have hβ := half_alphaExp_mem hε
  have hne {x y : Site} (hx : x ∈ S) (hy : y ∈ S) : x - P.reflect y ≠ 0 := fun h => by
    have h1 := P.height_reflect y
    rw [← sub_eq_zero.mp h] at h1
    linarith [ha x hx, ha y hy]
  have hres {x y : Site} (hx : x ∈ S) (hy : y ∈ S) :=
    (kineticResolvent ε hε.1 (by linarith [hε.2]) _ (hne hx hy)).2
  have hsin : 0 ≤ Real.sin (Real.pi * (alphaExp ε / 2)) / Real.pi := by
    have hpi := Real.pi_pos
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le hβ.1.le) (mul_le_of_le_one_right hpi.le hβ.2.le)) hpi.le
  have hform : ∑ x ∈ S, ∑ y ∈ S, a x * -kineticKernel ε (x - P.reflect y) * a y = Real.sin (Real.pi * (alphaExp ε / 2)) / Real.pi *
      ∫ s in Set.Ioi (0 : ℝ), ∑ x ∈ S, ∑ y ∈ S, a x * (s ^ (alphaExp ε / 2) * laplaceKernel (fun u => (u + s)⁻¹) (x - P.reflect y)) * a y := by
    rw [integral_finsetSum _ fun x hx => integrable_finsetSum _ fun y hy => ((hres hx hy).1.const_mul _).mul_const _, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [integral_finsetSum _ fun y hy => ((hres hx hy).1.const_mul _).mul_const _, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [integral_mul_const, integral_const_mul, (hres hx hy).2]
    ring
  rw [hform]
  refine mul_nonneg hsin (setIntegral_nonneg measurableSet_Ioi fun s hs => ?_)
  have h := mul_nonneg (Real.rpow_nonneg (le_of_lt hs) (alphaExp ε / 2)) (resolventReflectionPositiveLattice s hs P S a ha)
  simp_rw [mul_sum] at h
  refine h.trans_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  ring

/-- **The kernel of `-A` on a torus of even side is reflection positive** (`Phi44Eps.TorusKernelReflectionPositive.Stmt`, lines 1071 and 1095). -/
theorem torusKernelReflectionPositive : Phi44Eps.TorusKernelReflectionPositive.Stmt := by
  intro ε hε N _ hN i k a ha
  have hβ := half_alphaExp_mem hε
  set ϑ : TorusSite N → TorusSite N := fun y j => if j = i then ((k : ℕ) : ZMod N) - y j else y j
  set c := ∫ s in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (alphaExp ε / 2) s 1
  have hc : 0 < c := Real.integral_rpowIntegrand₀₁_one_pos hβ
  -- every entry with a nonzero coefficient is off the diagonal
  have hentry (x y : TorusSite N) :
      IntegrableOn (fun s : ℝ => a x * (s ^ (alphaExp ε / 2) * torusLaplaceKernel N (fun u => (u + s)⁻¹) (x - ϑ y)) * a y) (Set.Ioi 0) ∧
      a x * -torusKineticKernel N ε (x - ϑ y) * a y =
        c⁻¹ * ∫ s in Set.Ioi (0 : ℝ), a x * (s ^ (alphaExp ε / 2) * torusLaplaceKernel N (fun u => (u + s)⁻¹) (x - ϑ y)) * a y := by
    by_cases hx : a x = 0
    · simp [hx]
    by_cases hy : a y = 0
    · simp [hy]
    have hne : x - ϑ y ≠ 0 := fun h => by
      refine half_ne hN (ha x hx) (ha y hy) ?_
      have h1 := congrFun (sub_eq_zero.mp h) i
      simpa only [ϑ, ite_true] using h1
    obtain ⟨h1, h2⟩ := torus_resolvent hβ hne
    refine ⟨(h1.const_mul _).mul_const _, ?_⟩
    rw [integral_mul_const, integral_const_mul, h2]
    ring
  have hform : ∑ x, ∑ y, a x * -torusKineticKernel N ε (x - ϑ y) * a y = c⁻¹ *
      ∫ s in Set.Ioi (0 : ℝ), ∑ x, ∑ y, a x * (s ^ (alphaExp ε / 2) * torusLaplaceKernel N (fun u => (u + s)⁻¹) (x - ϑ y)) * a y := by
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hentry x y).1, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => (hentry x y).1, mul_sum]
    exact sum_congr rfl fun y _ => (hentry x y).2
  rw [hform]
  refine mul_nonneg (inv_nonneg.mpr hc.le) (setIntegral_nonneg measurableSet_Ioi fun s hs => ?_)
  have h := mul_nonneg (Real.rpow_nonneg (le_of_lt hs) (alphaExp ε / 2)) (resolventReflectionPositiveTorus s hs N hN i k a ha)
  simp_rw [mul_sum] at h
  refine h.trans_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  ring

end Phi44Eps.Proofs
