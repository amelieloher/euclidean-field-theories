module

public import SigmaModel.Proofs.Spin.Covariance.FoldedLeading

/-! L3673. The periodized leading covariance has uniform exponential
decay in the distance of the two ancestors. -/

public section

namespace SigmaModel.SpinCovarianceProof

open ObsTorus SpinSource

/-- Weighted absolute sums of the projected rows follow directly from the
planar cubic exponential row budget. -/
theorem folded_star_row {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (p : Lattice → ℝ) (o : Lattice) {a c B : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hp : StarLe c o p B) :
    (∑ u, |∑' z : {z // T.proj z = u}, p z.1| * Real.exp (a*T.dist (T.proj o) u)) ≤ B := by
  let K := fun (_ : Unit) y => p y
  have hsum (s : Finset Lattice) :
      ∑ y ∈ s, Real.exp (a*euclNorm (o-y))*‖K () y‖ ≤ B := by
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hp s)
    rw [show o-y = -(y-o) by abel,euclNorm_neg]
    have hd := euclNorm_nonneg (y-o)
    have h₁ : 1 ≤ (1+euclNorm (y-o))^3 := one_le_pow₀ (by linarith)
    rw [show ‖K () y‖ = |p y| from Real.norm_eq_abs _]
    refine (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hac hd)) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h₁
  have hs : Summable (fun y => Real.exp (a*euclNorm (o-y))*‖K () y‖) :=
    summable_of_sum_le (fun _ => by positivity) hsum
  have h := Tools.fold_weighted_row_bound (fun (_ : Unit) => ()) T.proj K
    (fun _ y => euclNorm (o-y)) (fun _ u => T.dist (T.proj o) u) ()
    (fun y => mul_le_mul_of_nonneg_left (dist_sub_le T o y) ha)
    ⟨hs,Real.tsum_le_of_sum_le (fun _ => by positivity) hsum⟩
  simpa only [K,foldKernel,Real.norm_eq_abs,tsum_fintype,mul_comm] using h.2

/-- The mixed periodized bilinear row has exponential decay. -/
theorem folded_leading_decay {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (p q : Lattice → ℝ) (o o' : Lattice) (a c B K : ℝ)
    (ha : 0 ≤ a) (hac : a ≤ c) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hp : StarLe c o p B) (hq : StarLe c o' q B) (C : Lattice → Lattice → ℝ)
    (hC : KernelLe (fun x y => euclNorm (x-y)) a C K K) :
    |∑ u : G, ∑ v : G, (∑' i : {i // T.proj i = u}, p i.1)*
      foldKernel T.lift T.proj C u v*(∑' i : {i // T.proj i = v}, q i.1)| ≤
      K*B^2*Real.exp (-a*T.dist (T.proj o) (T.proj o')) := by
  apply finite_mixed_row_decay T.dist (Tools.dist_triangle T) (Tools.dist_symm T)
    (T.proj o) (T.proj o') a K B ha hK hB
  · intro u v
    have h := (Finset.single_le_sum (s := Finset.univ)
      (f := fun j => Real.exp (a*T.dist u j)*|foldKernel T.lift T.proj C u j|)
      (fun _ _ => by positivity) (Finset.mem_univ v)).trans (folded_covariance_row T ha C hC u)
    rw [neg_mul,← neg_mul,show -a*T.dist u v = -(a*T.dist u v) by ring,
      Real.exp_neg,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos _)).2
    simpa only [mul_comm] using h
  · exact folded_star_row T p o ha hac hp
  · exact folded_star_row T q o' ha hac hq

end SigmaModel.SpinCovarianceProof
