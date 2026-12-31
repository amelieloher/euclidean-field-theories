module

public import SigmaModel.Proofs.Lift.Gluing.Derivative

/-! Column divergence and its relabelling, used for the exact comparison of L4058. -/

public section

namespace SigmaModel.LiftGluingTools

open scoped Matrix
open Filter Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

theorem jointDiv_single (S : Config X n → Config Y n → ℝ) (U : LiftKernel X Y n)
    (q : Config X n) (V : Config Y n) (α : LiftLabel Y n) :
    liftJointDiv S U (Pi.single α 1) q V =
      (∑ x : LiftLabel X n, (U q V x α * liftBasisDeriv x (fun v => S v V) q -
        liftBasisDeriv x (fun v => U v V x α) q)) +
      liftBasisDeriv α (S q) V := by
  classical
  unfold liftJointDiv liftDiv
  have hcol (v : Config X n) : U v V *ᵥ Pi.single α 1 = fun x => U v V x α := by
    funext x
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  simp_rw [hcol]
  simp [Pi.single_apply, ite_mul]

/-- Joint divergence is covariant when both the action and the lift are relabelled. -/
theorem jointDiv_relabel (e : Equiv.Perm X) (p : Equiv.Perm Y)
    (S : Config X n → Config Y n → ℝ) (U : LiftKernel X Y n)
    (hS : ∀ q V, S (q ∘ e) (V ∘ p) = S q V)
    (hU : ∀ q V x α, U (q ∘ e) (V ∘ p) x α = U q V (e x.1, x.2) (p α.1, α.2))
    (q : Config X n) (V : Config Y n) (α : LiftLabel Y n) :
    liftJointDiv S U (Pi.single α 1) (q ∘ e) (V ∘ p) =
      liftJointDiv S U (Pi.single (p α.1, α.2) 1) q V := by
  classical
  rw [jointDiv_single, jointDiv_single]
  congr 1
  · apply Fintype.sum_equiv (e.prodCongr (Equiv.refl _))
    intro x
    rw [hU]
    congr 1
    · congr 1
      apply basisDeriv_congr (c := 0)
      filter_upwards [] with t
      rw [siteCurve_reindex, hS, add_zero]
      rfl
    · apply basisDeriv_congr (c := 0)
      filter_upwards [] with t
      rw [siteCurve_reindex, hU, add_zero]
      rfl
  · apply basisDeriv_congr (c := 0)
    filter_upwards [] with t
    rw [siteCurve_reindex, hS, add_zero]

omit [Fintype X] in
private theorem zero_outside {A : Type} (U : Config X n → A → ℝ)
    (a : A) (q : Config X n) (x : LiftLabel X n) (h : ∀ v, U v a = 0) :
    liftBasisDeriv x (fun v => U v a) q = 0 := by
  unfold liftBasisDeriv locWordDeriv
  simp [h]

/-- The joint divergence of one column can be summed over any set containing its support
for all input configurations. -/
theorem jointDiv_restrict (S : Config X n → Config Y n → ℝ) (U : LiftKernel X Y n)
    (q : Config X n) (V : Config Y n) (α : LiftLabel Y n) (B : Finset (LiftLabel X n))
    (hB : ∀ x ∉ B, ∀ v, U v V x α = 0) :
    liftJointDiv S U (Pi.single α 1) q V =
      (∑ x ∈ B, (U q V x α * liftBasisDeriv x (fun v => S v V) q -
        liftBasisDeriv x (fun v => U v V x α) q)) +
      liftBasisDeriv α (S q) V := by
  classical
  rw [jointDiv_single]
  congr 1
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
  · intro x hx
    have hx' : x ∉ B := (Finset.mem_sdiff.mp hx).2
    rw [hB x hx', zero_mul, zero_outside (fun v (_ : Unit) => U v V x α) () q x
      (hB x hx'), sub_zero]
  · exact fun _ _ => rfl

end SigmaModel.LiftGluingTools
