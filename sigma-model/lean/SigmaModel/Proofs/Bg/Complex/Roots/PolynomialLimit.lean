module

public import SigmaModel.Statements.Bg.Complex.Hurwitz
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Locally uniform convergence of bounded-degree polynomials

Proves `PolynomialLimit.Stmt`, used at L6426, L6433–L6436, L6462 and L6491.

-/

public section

open Filter MvPolynomial Set
open scoped BigOperators Topology

namespace SigmaModel.Bg

private theorem evalOnDegreeBound {d D : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (hp : p.totalDegree ≤ D) (z : Fin d → ℂ) :
    eval z p = ∑ k ∈ (Finsupp.finite_of_degree_le (σ := Fin d) D).toFinset,
      p.coeff k * ∏ j, z j ^ k j := by
  classical
  rw [eval_eq']
  refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_
  · exact (Set.Finite.mem_toFinset _).mpr ((le_totalDegree hk).trans hp)
  · rw [notMem_support_iff.mp hk, zero_mul]


theorem PolynomialLimit.proof : PolynomialLimit.Stmt := by
  classical
  intro ι l d D p q hp hq h
  let S := (Finsupp.finite_of_degree_le (σ := Fin d) D).toFinset
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro Q hQ
  have hc (k : Fin d →₀ ℕ) : Continuous fun z : Fin d → ℂ => ∏ j, z j ^ k j :=
    continuous_finsetProd _ fun j _ => (continuous_apply j).pow (k j)
  choose M hM using fun k => hQ.exists_bound_of_continuousOn (hc k).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbound : Tendsto (fun i => ∑ k ∈ S, ‖(p i).coeff k - q.coeff k‖ * |M k|) l (𝓝 0) := by
    have hsum : Tendsto (fun i => ∑ k ∈ S, ‖(p i).coeff k - q.coeff k‖ * |M k|)
        l (𝓝 (∑ k ∈ S, 0 * |M k|)) := by
      refine tendsto_finsetSum _ fun k _ => Tendsto.mul_const _ ?_
      exact tendsto_iff_norm_sub_tendsto_zero.mp (h k)
    simpa using hsum
  filter_upwards [hbound.eventually (gt_mem_nhds hε)] with i hi z hz
  refine lt_of_le_of_lt ?_ hi
  rw [dist_comm, dist_eq_norm, evalOnDegreeBound _ (hp i), evalOnDegreeBound _ hq,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM k z hz).trans (le_abs_self _)) (norm_nonneg _)

end SigmaModel.Bg
