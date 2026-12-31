module

public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Statements.Foundations.Fnd.Inequalities

/-!
# The reference inequalities in Proposition 7.1

The block Poincaré and torus Sobolev–Hardy inputs give paper lines 684 and 694.
Testing the torus bound on the constant-one field gives positivity of its constant.
-/

open scoped Matrix

namespace Phi44.Proofs

public theorem gaussianReferenceInequalities_of (_h1 : NeumannPoincare.box.Stmt)
    (h2 : BlockPoincare.Stmt) (_h3 : ConjugationIdentity.Stmt) (_h4 : HardyR4.Stmt)
    (_h5 : LatticeSobolevHardy.Stmt) (h6 : TorusSobolevHardy.Stmt) :
    GaussianReference.inequalities.Stmt := by
  refine ⟨?_, ?_⟩
  · intro b _ _ hb N' _ f
    exact h2 b N' hb f
  · obtain ⟨C, hC⟩ := h6
    refine ⟨C, ?_, fun b hb N _ hN x₀ f => hC b N hb hN f x₀⟩
    let f : TorusField 1 := fun _ => 1
    have hLap : laplacian 1 *ᵥ f = 0 := by
      funext x
      rw [laplacian_mulVec_apply]
      norm_num [f]
    have hsum : 0 < ∑ _x : TorusSite 1, (1 : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Nat.cast_pos]
        using (Fintype.card_pos (α := TorusSite 1))
    have htest := hC 1 1 (by rfl) (by rfl) f 0
    rw [Matrix.add_mulVec, Matrix.neg_mulVec, hLap, Matrix.smul_mulVec, Matrix.one_mulVec] at htest
    simp only [Nat.cast_one, one_pow, inv_one, one_smul, neg_zero, zero_add] at htest
    have hleft : 0 < Real.sqrt (∑ x, f x ^ 4) + ∑ x, f x ^ 2 / (1 + torusDist x 0) ^ 2 := by
      refine add_pos_of_pos_of_nonneg (Real.sqrt_pos_of_pos ?_) (Finset.sum_nonneg fun x _ => ?_)
      · simpa only [f, one_pow] using hsum
      · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hright : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun x _ => mul_self_nonneg (f x)
    exact pos_of_mul_pos_left (hleft.trans_le htest) hright

end Phi44.Proofs
