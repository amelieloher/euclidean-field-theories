module

public import YMFlow.M2.Proofs.HeatOps.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# x.heatops: products of absolutely convergent real sums over tuples
-/

@[expose] public section

noncomputable section

open Function

namespace YMFlow.M2.Proofs.HeatOps

theorem summable_pi_prod_nonneg {Y : Type} : ∀ (d : ℕ) (g : Fin d → Y → ℝ), (∀ k, Summable (g k)) →
    (∀ k y, 0 ≤ g k y) → Summable fun Z : Fin d → Y => ∏ k, g k (Z k)
  | 0, g, _, _ => by simpa using (Summable.of_finite (f := fun _ : Fin 0 → Y => (1 : ℝ)))
  | d + 1, g, hg, h0 => by
    have ih := summable_pi_prod_nonneg d (fun k => g k.succ) (fun k => hg k.succ) (fun k => h0 k.succ)
    have h := Summable.mul_of_nonneg (hg 0) ih (fun z => h0 0 z) (fun Z => Finset.prod_nonneg fun k _ => h0 _ _)
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => Y).summable_iff]
    refine h.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem tsum_pi_prod_real {Y : Type} : ∀ (d : ℕ) (g : Fin d → Y → ℝ), (∀ k, Summable fun z => |g k z|) →
    ∑' Z : Fin d → Y, ∏ k, g k (Z k) = ∏ k, ∑' z, g k z
  | 0, g, _ => by simp
  | d + 1, g, hg => by
    have ih := tsum_pi_prod_real d (fun k => g k.succ) (fun k => hg k.succ)
    have hn : Summable fun Z : Fin d → Y => ‖∏ k, g k.succ (Z k)‖ := by
      have := summable_pi_prod_nonneg d (fun k z => |g k.succ z|) (fun k => hg k.succ) (fun k z => abs_nonneg _)
      refine this.congr fun Z => ?_
      rw [Real.norm_eq_abs, Finset.abs_prod]
    have h0 : Summable fun z => ‖g 0 z‖ := by simpa [Real.norm_eq_abs] using hg 0
    rw [Fin.prod_univ_succ, ← ih, tsum_mul_tsum_of_summable_norm h0 hn,
      ← (Fin.consEquiv fun _ : Fin (d + 1) => Y).tsum_eq]
    refine tsum_congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

end YMFlow.M2.Proofs.HeatOps
