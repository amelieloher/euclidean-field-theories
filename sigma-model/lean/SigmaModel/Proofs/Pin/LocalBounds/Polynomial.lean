module

public import SigmaModel.Proofs.Lift.Velocity.Polynomial
public import SigmaModel.Proofs.Lift.Edge.Polynomial

/-! Directional derivative of the weighted velocity polynomial, L4495–L4502. -/

public section

namespace SigmaModel.PinLocalBoundsAux

open MvPolynomial

private theorem monomial_degree_one {I : Type*} (m : I →₀ ℕ)
    (h : m.sum (fun _ e => e) ≤ 1) :
    m = 0 ∨ ∃ i, m = Finsupp.single i 1 := by
  classical
  by_cases hm : m = 0
  · exact Or.inl hm
  · right
    have hpos : 0 < m.sum (fun _ e => e) := by
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra! hzero
        exact hm (Finsupp.ext hzero)
      have hmem := Finsupp.mem_support_iff.mpr hi
      exact (Nat.pos_of_ne_zero hi).trans_le
        (Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hmem)
    exact (Finsupp.sum_eq_one_iff m).mp (by omega)

/-- The first derivative of a degree-one polynomial is controlled by its weighted
coefficient norm, with a separate bound on each coordinate of the direction. -/
theorem affine_direction {I : Type*} [Fintype I] (P : MvPolynomial I ℝ)
    (hP : P.totalDegree ≤ 1) (w : I → ℝ)
    (z v : I → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ i, |v i| ≤ M * w i) :
    |fderiv ℝ (fun y : I → ℝ => P.eval y) z v| ≤ M * liftPolyNorm w P := by
  classical
  have hm (m : I →₀ ℕ) (hm : m ∈ P.support) :
      ∃ F : (I → ℝ) → ℝ, (fun y => (monomial m (P.coeff m)).eval y) = F ∧
        Differentiable ℝ F ∧
        |fderiv ℝ F z v| ≤ M * (|P.coeff m| * m.prod (fun i e => w i ^ e)) := by
    rcases monomial_degree_one m ((le_totalDegree hm).trans hP) with rfl | ⟨i,rfl⟩
    · refine ⟨fun _ => P.coeff 0, ?_, differentiable_const _, ?_⟩
      · funext y
        simp
      · simp
        positivity
    · let l : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      refine ⟨fun y => P.coeff (Finsupp.single i 1) * l y, ?_,
        (differentiable_const _).mul l.differentiable, ?_⟩
      · funext y
        simp [eval_monomial, Finsupp.prod_single_index, l]
      · rw [fderiv_const_mul l.differentiable.differentiableAt, l.fderiv]
        change |P.coeff (Finsupp.single i 1) * v i| ≤ _
        rw [abs_mul, Finsupp.prod_single_index (by simp), pow_one]
        calc
          _ ≤ |P.coeff (Finsupp.single i 1)| * (M * w i) :=
            mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
          _ = _ := by ring
  have hdiff (m : I →₀ ℕ) (hm' : m ∈ P.support) :
      Differentiable ℝ (fun y => (monomial m (P.coeff m)).eval y) :=
    by obtain ⟨F, hF, hf, _⟩ := hm m hm'; rwa [hF]
  have hbound (m : I →₀ ℕ) (hm' : m ∈ P.support) :
      |fderiv ℝ (fun y => (monomial m (P.coeff m)).eval y) z v| ≤
        M * (|P.coeff m| * m.prod (fun i e => w i ^ e)) :=
    by obtain ⟨F, hF, _, hf⟩ := hm m hm'; rwa [hF]
  have he : (fun y : I → ℝ => P.eval y) =
      fun y => ∑ m ∈ P.support, (monomial m (P.coeff m)).eval y := by
    funext y
    rw [← map_sum, P.support_sum_monomial_coeff]
  rw [he, fderiv_fun_sum (fun m hm => (hdiff m hm).differentiableAt)]
  simp only [sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold liftPolyNorm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hbound

end SigmaModel.PinLocalBoundsAux
