module

public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Functions of the Laplacian of the torus

The target is `torusFunctionalCalculus` (`paper/phi44eps.tex`, lines 8658, 8838): products of functions of `-Δ` are convolutions of the kernels, and `D_r` is the function
`cutMultiplier ε r` of `-Δ`. The kernel depends linearly on the symbol through its finitely many values on the momenta, which are nonnegative; so derivatives in a parameter
pass from the symbol to the kernel (`hasDerivAt_torusLaplaceKernel`).
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace LowerKernel

variable {N : ℕ} [NeZero N]

/-- Only the values of the symbol on `[0,∞)` matter. -/
theorem torusLaplaceKernel_congr {S T : ℝ → ℝ} (h : ∀ X, 0 ≤ X → S X = T X) : torusLaplaceKernel N S = torusLaplaceKernel N T := by
  funext x
  simp only [torusLaplaceKernel, h _ (Fourier.lapSymbol_nonneg _)]

theorem torusLaplaceKernel_const_mul (c : ℝ) (S : ℝ → ℝ) (x : TorusSite N) :
    torusLaplaceKernel N (fun X => c * S X) x = c * torusLaplaceKernel N S x := by
  simp only [torusLaplaceKernel, mul_assoc, ← Finset.mul_sum]
  ring

theorem torusLaplaceKernel_sub (S T : ℝ → ℝ) (x : TorusSite N) :
    torusLaplaceKernel N (fun X => S X - T X) x = torusLaplaceKernel N S x - torusLaplaceKernel N T x := by
  simp only [torusLaplaceKernel, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- The kernel of a product is the convolution of the kernels. -/
theorem torusLaplaceKernel_mul (S T : ℝ → ℝ) (x : TorusSite N) :
    torusLaplaceKernel N (fun X => S X * T X) x = ∑ y, torusLaplaceKernel N S (x - y) * torusLaplaceKernel N T y :=
  ((torusFourier N).2.2.2.2.1 S T x).symm

theorem torusLaplaceKernel_neg (S : ℝ → ℝ) (x : TorusSite N) : torusLaplaceKernel N S (-x) = torusLaplaceKernel N S x :=
  (torusFourier N).2.2.2.2.2.1 S x

theorem sum_torusLaplaceKernel (S : ℝ → ℝ) : ∑ x, torusLaplaceKernel N S x = S 0 := (torusFourier N).2.2.2.2.2.2.1 S

/-- The kernel of the identity. -/
theorem torusLaplaceKernel_one (x : TorusSite N) : torusLaplaceKernel N (fun _ => 1) x = if x = 0 then 1 else 0 := by
  have h := Fourier.torusLaplaceKernel_eq_sum_char (fun _ => 1) x
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [Complex.ofReal_one, one_mul, Fourier.sum_torusChar] at h
  split_ifs at h ⊢
  · rw [← mul_pow, inv_mul_cancel₀ hN, one_pow] at h
    exact_mod_cast h
  · rw [mul_zero] at h
    exact_mod_cast h

/-- A derivative in a parameter passes from the symbol to the kernel. -/
theorem hasDerivAt_torusLaplaceKernel {S : ℝ → ℝ → ℝ} {S' : ℝ → ℝ} {t : ℝ} (h : ∀ X, 0 ≤ X → HasDerivAt (fun s => S s X) (S' X) t)
    (x : TorusSite N) : HasDerivAt (fun s => torusLaplaceKernel N (S s) x) (torusLaplaceKernel N S' x) t :=
  (HasDerivAt.fun_sum fun _ _ => (h _ (Fourier.lapSymbol_nonneg _)).mul_const _).const_mul _

/-- `D_r` is the function `cutMultiplier ε r` of `-Δ` on the torus. -/
theorem torusCutKernel_eq {ε r : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : 0 < r) (x : TorusSite N) :
    torusCutKernel N ε r x = torusLaplaceKernel N (cutMultiplier ε r) x := by
  have hβ := (Cutoff.half_alphaExp_bounds hε hε1).1
  have hr2 : 0 < r ^ 2 := by positivity
  have hint (s : ℝ) (hs : 0 ≤ s) : IntegrableOn (fun t : ℝ => Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2)) (Ioi (r ^ 2)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by linarith) hr2).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
    have ht0 : 0 < t := hr2.trans ht
    have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
    refine mul_le_of_le_one_left hp (Real.exp_le_one_iff.mpr ?_)
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg ht0.le hs)
  have hinner (t : ℝ) : torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2) = (N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N,
      Real.exp (-t * lapSymbol (torusMomentum k)) * t ^ (-1 - alphaExp ε / 2) * Real.cos (momentumDot (torusMomentum k) (torusRep x)) := by
    rw [torusHeatKernel, torusLaplaceKernel, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [torusCutKernel]
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => (hint _ (Fourier.lapSymbol_nonneg (torusMomentum k))).mul_const _]
  simp_rw [integral_mul_const]
  rw [torusLaplaceKernel]
  simp_rw [cutMultiplier, mul_assoc (subordConst ε)]
  rw [← Finset.mul_sum]
  ring

theorem cutMultiplier_pos {ε r : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : 0 < r) {X : ℝ} (hX : 0 ≤ X) : 0 < cutMultiplier ε r X := by
  have hβ := (Cutoff.half_alphaExp_bounds hε hε1).1
  have hr2 : 0 < r ^ 2 := by positivity
  refine mul_pos (Cutoff.subordConst_pos hε hε1) ?_
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t * X) * t ^ (-1 - alphaExp ε / 2)) (Ioi (r ^ 2)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by linarith) hr2).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
    have ht0 : 0 < t := hr2.trans ht
    have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
    refine mul_le_of_le_one_left hp (Real.exp_le_one_iff.mpr ?_)
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg ht0.le hX)
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hr2.trans ht).le _))) hint]
  have hs : Ioi (r ^ 2) ⊆ Function.support (fun t : ℝ => Real.exp (-t * X) * t ^ (-1 - alphaExp ε / 2)) := fun t ht =>
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hr2.trans ht) _)).ne'
  rw [inter_eq_self_of_subset_right hs, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

end LowerKernel

open LowerKernel

/-- **Functions of the Laplacian of the torus** (`Phi44Eps.TorusFunctionalCalculus.Stmt`, lines 8658, 8838). -/
theorem torusFunctionalCalculus : Phi44Eps.TorusFunctionalCalculus.Stmt := by
  intro N _
  refine ⟨fun S T => ?_, fun x => torusLaplaceKernel_one x, fun S => ⟨sum_torusLaplaceKernel S, torusLaplaceKernel_neg S⟩, fun ε hε r hr =>
    ⟨funext (torusCutKernel_eq hε.1 hε.2 hr), fun X hX => ⟨cutMultiplier_pos hε.1 hε.2 hr hX, Cutoff.cutMultiplier_le hε.1 hε.2 hr hX, ?_⟩⟩⟩
  · rw [Matrix.circulant_mul]
    congr 1
    funext x
    exact (torusLaplaceKernel_mul S T x).symm
  · have h := Cutoff.hasDerivAt_cutMultiplier hε.1 hε.2 hr hX
    rwa [neg_mul] at h

end Phi44Eps.Proofs
