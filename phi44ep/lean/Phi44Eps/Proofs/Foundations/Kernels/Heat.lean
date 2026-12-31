module

public import Phi44Eps.Statements.Foundations.P1a.Kernels
public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.HeatLine.Basic
import Phi44Eps.Proofs.Foundations.HeatLine.Product
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The heat kernel of `ℤ³` and of the torus

The targets are `heatKernelEquation` and `heatKernelBasic` (`paper/phi44eps.tex`, lines 170–171, 186–203, 1526). On `ℤ³` the kernel is a product of three heat kernels of `ℤ`.
The semigroup property is the product of the symbols. On the torus the kernel at `x` is the sum of the kernel on `ℤ³` over the sites that project to `x`, by the
orthogonality of the characters; so it is nonnegative.
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs

namespace Kernels

/-- The product of three summable nonnegative families on `ℤ` is summable on `ℤ³`, with the product of the sums. -/
private theorem hasSum_prod_three {f : ℤ → ℝ} {a : ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf : HasSum f a) :
    HasSum (fun x : Site => ∏ k, f (x k)) (a * (a * a)) := by
  have h2 : HasSum (fun p : ℤ × ℤ => f p.1 * f p.2) (a * a) := hf.mul hf (hf.summable.mul_of_nonneg hf.summable hf0 hf0)
  have h3 : HasSum (fun p : ℤ × ℤ × ℤ => f p.1 * (f p.2.1 * f p.2.2)) (a * (a * a)) :=
    hf.mul h2 (hf.summable.mul_of_nonneg h2.summable hf0 fun p => mul_nonneg (hf0 _) (hf0 _))
  let e : Site ≃ ℤ × ℤ × ℤ :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun x => by funext k; fin_cases k <;> rfl
      right_inv := fun p => rfl }
  refine (e.hasSum_iff.mpr h3).congr_fun fun x => ?_
  rw [Fin.prod_univ_three, mul_assoc]
  rfl

theorem heatKernel_zero (x : Site) : heatKernel 0 x = if x = 0 then 1 else 0 := by
  rw [heatKernelProduct 0 x]
  simp_rw [HeatLine.lineHeatKernel_zero]
  split_ifs with h
  · simp [h]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

theorem heatKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Site) : 0 ≤ heatKernel t x := by
  rw [heatKernelProduct t x]
  exact Finset.prod_nonneg fun k _ => HeatLine.lineHeatKernel_nonneg ht _

theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : Site) : 0 < heatKernel t x := by
  rw [heatKernelProduct t x]
  exact Finset.prod_pos fun k _ => HeatLine.lineHeatKernel_pos ht _

theorem hasSum_heatKernel {t : ℝ} (ht : 0 ≤ t) : HasSum (heatKernel t) 1 := by
  have h := hasSum_prod_three (HeatLine.lineHeatKernel_nonneg ht) (HeatLine.hasSum_lineHeatKernel_one t)
  rw [one_mul, one_mul] at h
  exact h.congr_fun fun x => heatKernelProduct t x

theorem heatKernel_le_one {t : ℝ} (ht : 0 ≤ t) (x : Site) : heatKernel t x ≤ 1 :=
  le_hasSum (hasSum_heatKernel ht) x fun y _ => heatKernel_nonneg ht y

/-- The heat equation. -/
theorem hasDerivAt_heatKernel (t : ℝ) (x : Site) : HasDerivAt (fun s => heatKernel s x)
    (∑ k : Fin 3, (heatKernel t (x + Pi.single k 1) + heatKernel t (x - Pi.single k 1) - 2 * heatKernel t x)) t := by
  have h (k : Fin 3) := HeatLine.hasDerivAt_lineHeatKernel t (x k)
  have hp := ((h 0).mul (h 1)).mul (h 2)
  have he : (fun s => heatKernel s x) = fun s => lineHeatKernel s (x 0) * lineHeatKernel s (x 1) * lineHeatKernel s (x 2) := by
    funext s
    rw [heatKernelProduct s x, Fin.prod_univ_three]
  rw [he]
  refine hp.congr_deriv ?_
  simp only [heatKernelProduct t _, Fin.sum_univ_three, Fin.prod_univ_three, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, add_zero, sub_zero, Pi.mul_apply]
  ring

theorem continuous_heatKernel (x : Site) : Continuous fun t => heatKernel t x :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heatKernel t x).continuousAt

theorem heatKernel_signedPermutation (t : ℝ) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (x : Site) :
    heatKernel t (signedPermutation σ s x) = heatKernel t x := by
  have h (k : Fin 3) : lineHeatKernel t (signedPermutation σ s x k) = lineHeatKernel t (x (σ k)) := by
    unfold signedPermutation
    rcases Int.units_eq_one_or (s k) with hk | hk
    · simp [hk]
    · simp [hk, HeatLine.lineHeatKernel_neg]
  rw [heatKernelProduct t _, heatKernelProduct t x]
  simp_rw [h]
  exact Equiv.prod_comp σ fun k => lineHeatKernel t (x k)

private theorem continuous_heatSymbol (t : ℝ) : Continuous fun s : ℝ => Real.exp (-t * s) := by fun_prop

private theorem integrableOn_heatSymbol (t : ℝ) : IntegrableOn (fun p => Real.exp (-t * lapSymbol p)) brillouinZone :=
  ((continuous_heatSymbol t).comp Fourier.continuous_lapSymbol).continuousOn.integrableOn_compact Fourier.isCompact_brillouinZone

/-- The symbol of the heat kernel. -/
private theorem latticeFourier_heatKernel {t : ℝ} (ht : 0 ≤ t) (p : Space) :
    Phi44Eps.latticeFourier (heatKernel t) p = (Real.exp (-t * lapSymbol p) : ℂ) := by
  have h := latticeFourier.2.2.2.1 (fun s => Real.exp (-t * s)) (continuous_heatSymbol t).continuousOn (hasSum_heatKernel ht).summable p
  exact h

/-- The semigroup property on `ℤ³`. -/
theorem hasSum_heatKernel_mul {s t : ℝ} (ht : 0 ≤ t) (x : Site) :
    HasSum (fun y => heatKernel s y * heatKernel t (x - y)) (heatKernel (s + t) x) := by
  have hz (r : ℝ) (y : Site) : (heatKernel r y : ℂ) = zoneCoefficient (fun p => (Real.exp (-r * lapSymbol p) : ℂ)) y :=
    Fourier.laplaceKernel_eq_zoneCoefficient (F := fun u => Real.exp (-r * u)) (integrableOn_heatSymbol r) y
  have h := latticeFourier.2.2.1 (heatKernel t) (fun p => ((Real.exp (-s * lapSymbol p) : ℝ) : ℂ)) (hasSum_heatKernel ht).summable
    (Integrable.ofReal (integrableOn_heatSymbol s)) x
  have hm : (fun p => Phi44Eps.latticeFourier (heatKernel t) p * ((Real.exp (-s * lapSymbol p) : ℝ) : ℂ)) =
      fun p => ((Real.exp (-(s + t) * lapSymbol p) : ℝ) : ℂ) := by
    funext p
    rw [latticeFourier_heatKernel ht, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [hm, ← hz (s + t)] at h
  refine Complex.hasSum_ofReal.mp (h.congr_fun fun y => ?_)
  rw [← hz s, ← Complex.ofReal_mul, mul_comm]

/-! ### The torus -/

/-- The heat kernel of the torus is the sum of that of `ℤ³` over the sites with a given projection. -/
theorem hasSum_torusHeatKernel (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) (x : TorusSite N) :
    HasSum (fun z : Site => if torusProj N z = x then heatKernel t z else 0) (torusHeatKernel N t x) := by
  classical
  have hk (k : TorusSite N) : HasSum (fun z : Site => (heatKernel t z : ℂ) * Fourier.torusChar k (x - torusProj N z))
      ((Real.exp (-t * lapSymbol (torusMomentum k)) : ℝ) * Fourier.torusChar k x) := by
    have h := (Fourier.summable_latticeFourier (hasSum_heatKernel ht).summable (torusMomentum k)).hasSum
    change HasSum _ (Phi44Eps.latticeFourier (heatKernel t) (torusMomentum k)) at h
    rw [latticeFourier_heatKernel ht] at h
    refine (h.mul_right (Fourier.torusChar k x)).congr_fun fun z => ?_
    have hc : Complex.exp (-(momentumDot (torusMomentum k) z : ℂ) * Complex.I) = Fourier.torusChar k (-torusProj N z) := by
      have hn : -torusProj N z = torusProj N (-z) := by funext i; simp [torusProj]
      rw [hn, ← Fourier.exp_momentumDot_torusMomentum, Fourier.momentumDot_neg_right, Complex.ofReal_neg]
    rw [hc, sub_eq_add_neg, Fourier.torusChar_add_right]
    ring
  have hs := (hasSum_sum fun k (_ : k ∈ Finset.univ) => hk k).mul_left (((N : ℂ)⁻¹) ^ 3)
  rw [← Fourier.torusLaplaceKernel_eq_sum_char (fun u => Real.exp (-t * u)) x] at hs
  refine Complex.hasSum_ofReal.mp (hs.congr_fun fun z => ?_)
  rw [← Finset.mul_sum, Fourier.sum_torusChar]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  by_cases h : torusProj N z = x
  · rw [ite_eq_left h, ite_eq_left (sub_eq_zero.mpr h.symm)]
    field_simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (sub_eq_zero.mp h').symm]
    simp

theorem torusHeatKernel_nonneg (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) (x : TorusSite N) : 0 ≤ torusHeatKernel N t x :=
  (hasSum_torusHeatKernel N ht x).nonneg fun z => by split_ifs <;> simp [heatKernel_nonneg ht]

theorem sum_torusHeatKernel (N : ℕ) [NeZero N] (t : ℝ) : ∑ x, torusHeatKernel N t x = 1 := by
  have h := (torusFourier N).2.2.2.2.2.2.1 fun s => Real.exp (-t * s)
  simp only [mul_zero, Real.exp_zero] at h
  exact h

theorem torusHeatKernel_mul (N : ℕ) [NeZero N] (s t : ℝ) (x : TorusSite N) :
    ∑ y, torusHeatKernel N s y * torusHeatKernel N t (x - y) = torusHeatKernel N (s + t) x := by
  have h := (torusFourier N).2.2.2.2.1 (fun u => Real.exp (-t * u)) (fun u => Real.exp (-s * u)) x
  have hm : (fun u => Real.exp (-t * u) * Real.exp (-s * u)) = fun u => Real.exp (-(s + t) * u) := by
    funext u
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hm] at h
  refine Eq.trans (Finset.sum_congr rfl fun y _ => mul_comm _ _) h

end Kernels

open Kernels

/-- **The heat equation** (`Phi44Eps.HeatKernelEquation.Stmt`, line 171). -/
theorem heatKernelEquation : Phi44Eps.HeatKernelEquation.Stmt :=
  ⟨heatKernel_zero, hasDerivAt_heatKernel, fun _ ht => heatKernel_nonneg ht, fun _ ht => hasSum_heatKernel ht⟩

/-- **Heat kernel, elementary properties** (`Phi44Eps.HeatKernelBasic.Stmt`, lines 170, 186–203, 1526). -/
theorem heatKernelBasic : Phi44Eps.HeatKernelBasic.Stmt :=
  ⟨fun t ht => ⟨heatKernel_nonneg ht, hasSum_heatKernel ht, heatKernel_signedPermutation t, fun h => heatKernel_pos h⟩,
    fun _ _ _ ht x => hasSum_heatKernel_mul ht x,
    fun N _ => ⟨fun t ht => ⟨torusHeatKernel_nonneg N ht, sum_torusHeatKernel N t⟩, fun s t _ _ x => torusHeatKernel_mul N s t x⟩⟩

end Phi44Eps.Proofs
