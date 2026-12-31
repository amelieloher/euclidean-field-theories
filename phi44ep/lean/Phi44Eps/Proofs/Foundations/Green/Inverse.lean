module

public import Phi44Eps.Statements.Foundations.P1a.Kernels
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Green.Subordination
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Subordination

/-!
# `A⁻¹` is the inverse of `A`

The target is `greenKernelInverse` (`paper/phi44eps.tex`, line 150). The kernel of `A` is summable: by subordination `-A(x) ≥ 0` for `x ≠ 0`, and the sum of these
numbers over a finite set is at most `A(0)`, since `∑ₓ p_t(x) = 1`. So the symbol of `A` is `ω`, and the convolution of `A ∈ ℓ¹` with the coefficients of the
integrable function `1/ω` has the symbol `ω/ω = 1` almost everywhere.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Green

/-- The off-diagonal entries of `-A` have finite sums at most `A(0)`. -/
private theorem sum_neg_kineticKernel_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (s : Finset Site) (hs : (0 : Site) ∉ s) :
    ∑ x ∈ s, -kineticKernel ε x ≤ kineticKernel ε 0 := by
  have hc : 0 ≤ subordConst ε := by
    have h1 : 0 < alphaExp ε / 2 := by unfold alphaExp; linarith
    have h2 : 0 < 1 - alphaExp ε / 2 := by unfold alphaExp; linarith
    exact div_nonneg h1.le (Real.Gamma_pos_of_pos h2).le
  have hS := kineticSubordination ε hε hε1
  rw [Finset.sum_neg_distrib, neg_le_iff_add_nonneg, ← Finset.sum_insert hs, Finset.sum_congr rfl fun x _ => (hS x).2,
    ← Finset.mul_sum, ← integral_finsetSum _ fun x _ => (hS x).1]
  refine mul_nonneg hc (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq' (insert 0 s) (0 : Site) fun _ => (1 : ℝ),
    ite_eq_left (Finset.mem_insert_self 0 s)]
  have h := sum_le_hasSum (insert 0 s) (fun x _ => Kernels.heatKernel_nonneg ht.le x) (Kernels.hasSum_heatKernel ht.le)
  exact mul_nonneg (sub_nonneg.mpr h) (Real.rpow_nonneg ht.le _)

private theorem kineticKernel_nonpos {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {x : Site} (hx : x ≠ 0) : kineticKernel ε x ≤ 0 := by
  have h1 : 0 < alphaExp ε / 2 := by unfold alphaExp; linarith
  have h2 : 0 < 1 - alphaExp ε / 2 := by unfold alphaExp; linarith
  rw [(kineticSubordination ε hε hε1 x).2]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg h1.le (Real.Gamma_pos_of_pos h2).le)
    (setIntegral_nonpos measurableSet_Ioi fun t (ht : 0 < t) => ?_)
  rw [ite_eq_right hx, zero_sub]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Kernels.heatKernel_nonneg ht.le x)) (Real.rpow_nonneg ht.le _)

/-- The kernel of `A` is summable. -/
theorem summable_kineticKernel {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) : Summable (kineticKernel ε) := by
  have h : Summable fun x : Site => if x = 0 then 0 else -kineticKernel ε x := by
    refine summable_of_sum_le (c := kineticKernel ε 0) (fun x => ?_) fun s => ?_
    · by_cases hx : x = 0
      · simp [hx]
      · simpa [hx] using kineticKernel_nonpos hε hε1 hx
    · have he : ∑ x ∈ s, (if x = 0 then 0 else -kineticKernel ε x) = ∑ x ∈ s.erase 0, -kineticKernel ε x := by
        rw [← Finset.sum_erase s (a := (0 : Site)) (by simp)]
        exact Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
      rw [he]
      exact sum_neg_kineticKernel_le hε hε1 _ (Finset.notMem_erase 0 s)
  refine ((hasSum_ite_eq (0 : Site) (kineticKernel ε 0)).summable.sub h).congr fun x => ?_
  by_cases hx : x = 0 <;> simp [hx]

end Green

open Green

/-- **The Green function is the inverse of `A`** (`Phi44Eps.GreenKernelInverse.Stmt`, line 150). -/
theorem greenKernelInverse : Phi44Eps.GreenKernelInverse.Stmt := by
  intro ε hε hε1
  have hint := integrableOn_inv_latticeSymbol hε hε1
  refine ⟨hint, fun x => ?_⟩
  have hβ : 0 ≤ alphaExp ε / 2 := by unfold alphaExp; linarith
  have hsum := summable_kineticKernel hε hε1
  have hA (p : Space) : Phi44Eps.latticeFourier (kineticKernel ε) p = (latticeSymbol ε p : ℂ) :=
    latticeFourier.2.2.2.1 (fun s => s ^ (alphaExp ε / 2)) (Real.continuous_rpow_const hβ).continuousOn hsum p
  have hG (y : Site) : (greenKernel ε y : ℂ) = zoneCoefficient (fun p => ((latticeSymbol ε p)⁻¹ : ℝ)) y :=
    Fourier.laplaceKernel_eq_zoneCoefficient (F := fun s => (s ^ (alphaExp ε / 2))⁻¹) hint y
  have h := latticeFourier.2.2.1 (kineticKernel ε) (fun p => (((latticeSymbol ε p)⁻¹ : ℝ) : ℂ)) hsum (Integrable.ofReal hint) x
  have hone : zoneCoefficient (fun p => Phi44Eps.latticeFourier (kineticKernel ε) p * (((latticeSymbol ε p)⁻¹ : ℝ) : ℂ)) x =
      zoneCoefficient (fun _ => 1) x := by
    unfold zoneCoefficient
    congr 1
    refine integral_congr_ae (ae_lapSymbol_pos.mono fun p hp => ?_)
    have hω : latticeSymbol ε p ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    dsimp only
    rw [hA, ← Complex.ofReal_mul, mul_inv_cancel₀ hω, Complex.ofReal_one]
  rw [hone, Fourier.zoneCoefficient_one] at h
  refine Complex.hasSum_ofReal.mp ?_
  have hr : (((if x = 0 then 1 else 0 : ℝ)) : ℂ) = if x = 0 then 1 else 0 := by split_ifs <;> simp
  rw [hr]
  refine h.congr_fun fun y => ?_
  rw [← hG, Complex.ofReal_mul]

end Phi44Eps.Proofs
