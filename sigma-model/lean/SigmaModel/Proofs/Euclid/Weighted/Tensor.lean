module

public import SigmaModel.Statements.Euclid.Inverse

/-! Tensorization of the conjugated quadratic form, P2:L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open Finset
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [Fintype J] in
private theorem split_update (k : J) (A : J → I) (c : I) :
    (Equiv.piSplitAt k (fun _ => I)) (Function.update A k c) =
      (c, fun l : {l : J // l ≠ k} => A l) := by
  rw [Equiv.piSplitAt_apply]
  congr 1
  · simp
  · funext l
    exact Function.update_of_ne l.property _ _

omit [DecidableEq I] in
/-- A coercive form acting on one tensor index retains its coercivity. -/
theorem slot_coercive (k : J) (H : I → I → ℝ) (m : ℝ)
    (h : ∀ v : I → ℝ, m * (∑ a, v a ^ 2) ≤ ∑ a, ∑ c, v a * H a c * v c)
    (U : (J → I) → ℝ) :
    m * (∑ A, U A ^ 2) ≤
      ∑ A, ∑ c, U A * H (A k) c * U (Function.update A k c) := by
  let e := Equiv.piSplitAt k (fun _ => I)
  have hs (a : I) (v : {l : J // l ≠ k} → I) : (e.symm (a,v)) k = a := by
    simp [e, Equiv.piSplitAt_symm_apply]
  have hu (a c : I) (v : {l : J // l ≠ k} → I) :
      Function.update (e.symm (a,v)) k c = e.symm (c,v) := by
    apply e.injective
    rw [split_update, Equiv.apply_symm_apply]
    congr 1
    funext l
    simp [e, Equiv.piSplitAt_symm_apply, l.property]
  rw [← e.symm.sum_comp (fun A => U A ^ 2),
    ← e.symm.sum_comp (fun A => ∑ c, U A * H (A k) c * U (Function.update A k c))]
  simp only [Fintype.sum_prod_type, hs, hu]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (s := univ) (t := univ)]
  exact Finset.sum_le_sum fun v _ => h (fun a => U (e.symm (a,v)))

variable {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] {d j : ℕ}

/-- The weight on a tensor index is the product of its slot weights. -/
@[expose] def tensorWeight (w : Fin j → ι → ℝ) (A : EuclidIndex ι d j) : ℝ :=
  Real.exp (∑ k, w k (A k).1)

omit [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] in
theorem tensorWeight_pos (w : Fin j → ι → ℝ) (A : EuclidIndex ι d j) :
    0 < tensorWeight w A := Real.exp_pos _

omit [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] in
private theorem weight_update (w : Fin j → ι → ℝ) (A : EuclidIndex ι d j)
    (k : Fin j) (c : EuclidCoord ι d) :
    tensorWeight w A =
      Real.exp (w k (A k).1 - w k c.1) * tensorWeight w (Function.update A k c) := by
  unfold tensorWeight
  rw [← Real.exp_add]
  congr 1
  rw [← Finset.sum_erase_add _ _ (mem_univ k),
    ← Finset.sum_erase_add _ _ (mem_univ k)]
  simp only [Function.update_self]
  have he : ∑ l ∈ univ.erase k, w l (A l).1 =
      ∑ l ∈ univ.erase k, w l (Function.update A k c l).1 := by
    apply sum_congr rfl
    intro l hl
    rw [Function.update_of_ne (ne_of_mem_erase hl)]
  rw [he]
  ring

/-- The sum of conjugated Hessians has lower bound j γ / 2. -/
theorem tensor_coercive (hconj : EuclidConjugation.Stmt)
    (γ a M : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ)
    (hW : EuclidPotential W γ) (hB : EuclidRange W B a M)
    (w : Fin j → ι → ℝ)
    (hw : ∀ k x y, |w k x - w k y| ≤ euclidRate γ a M * dist x y)
    (z : EuclidCoords ι d) (u : EuclidTensor ι d j) :
    (j * γ / 2) * (∑ A, (tensorWeight w A * u A) ^ 2) ≤
      ∑ A, (tensorWeight w A)^2 * u A * euclidMass W z u A := by
  let U := fun A => tensorWeight w A * u A
  have hk (k : Fin j) := slot_coercive k
    (fun c e : EuclidCoord ι d => Real.exp (w k c.1 - w k e.1) * euclidHess W z c e)
    (γ / 2) (fun v => by
      simpa only [← mul_assoc, mul_comm (v _) (Real.exp _)] using
        hconj d γ a M W B hW hB (w k) (hw k) z v) U
  have h := Finset.sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin j))) => hk k)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold euclidMass
  simp only [mul_sum]
  rw [sum_comm]
  convert h using 1
  · rw [← mul_sum]
    dsimp [U]
    ring
  · apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro A _
    apply sum_congr rfl
    intro c _
    dsimp [U]
    rw [weight_update w A k c]
    ring

end
end SigmaModel.EuclidWeighted
