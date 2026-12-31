module

public import SigmaModel.Proofs.Geom.Sampling.Grid
public import SigmaModel.Proofs.Geom.Sampling.TaylorEstimate
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolute summation of the Taylor error, P2:L3982–3990
-/

public section

namespace SigmaModel.Sampling

open Set Filter
open scoped Topology

/-- A function supported on a finite set is absolutely summable, with the sum bounded
by its uniform bound times the cardinality. -/
theorem finite_abs_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) {b : ℝ}
    (hs : ∀ i ∉ s, f i = 0) (hb : ∀ i ∈ s, |f i| ≤ b) :
    Summable (fun i => |f i|) ∧ (∑' i, |f i|) ≤ (s.card : ℝ) * b := by
  have hz (i : ι) (hi : i ∉ s) : |f i| = 0 := by simp [hs i hi]
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  exact (Finset.sum_le_sum hb).trans_eq (by simp [nsmul_eq_mul])

/-- Absolute summation over a product when every row has a uniform support count and
its pointwise bound is controlled by a summable row budget. -/
theorem abs_sum_of_rows {ι κ : Type*} (f : ι × κ → ℝ) (s : ι → Finset κ)
    {N b : ℝ} (hb : 0 ≤ b) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hms : Summable m) (hc : ∀ i, ((s i).card : ℝ) ≤ N)
    (hz : ∀ i j, j ∉ s i → f (i, j) = 0)
    (hp : ∀ i j, j ∈ s i → |f (i, j)| ≤ b * m i) :
    Summable (fun ij => |f ij|) ∧ (∑' ij, |f ij|) ≤ N * b * ∑' i, m i := by
  have hrow (i : ι) := finite_abs_sum (s i) (fun j => f (i, j)) (hz i) (hp i)
  have hsum (i : ι) : (∑' j, |f (i, j)|) ≤ (N * b) * m i := by
    calc
      _ ≤ ((s i).card : ℝ) * (b * m i) := (hrow i).2
      _ ≤ N * (b * m i) := mul_le_mul_of_nonneg_right (hc i) (mul_nonneg hb (hm i))
      _ = _ := by ring
  have hcomp := (hms.mul_left (N * b)).of_nonneg_of_le
    (fun i => tsum_nonneg fun j => abs_nonneg (f (i, j))) hsum
  have hprod : Summable (fun ij => |f ij|) :=
    (summable_prod_of_nonneg (fun ij => abs_nonneg (f ij))).mpr
      ⟨fun i => (hrow i).1, hcomp⟩
  refine ⟨hprod, ?_⟩
  rw [hprod.tsum_prod]
  exact (hcomp.tsum_le_tsum hsum (hms.mul_left _)).trans_eq (hms.tsum_mul_left _)

/-- A function constant outside a norm ball has vanishing derivative there. -/
theorem fderiv_zero_of_exterior {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : E → F} {R : ℝ} {c : F}
    (hq : ∀ x, R < ‖x‖ → q x = c) {x : E} (hx : R < ‖x‖) :
    fderiv ℝ q x = 0 := by
  have he : q =ᶠ[𝓝 x] fun _ => c :=
    Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hx) (fun y hy => hq y hy)
  rw [he.fderiv_eq, fderiv_fun_const]
  rfl

end SigmaModel.Sampling
