module

public import SigmaModel.Defs.Pred.Matrix

/-! # Counting-measure adjoint of the lattice gradient (P2:L2386–2388). -/

public section

namespace SigmaModel.CutDiv

open SigmaModel.Pred

private theorem tsum_sum_finite {I J : Type*} (s : Finset I) (F : I → J → ℝ)
    (h : ∀ i ∈ s, Summable (F i)) :
    (∑' j, ∑ i ∈ s, F i j) = ∑ i ∈ s, ∑' j, F i j :=
  (hasSum_sum (fun i hi => (h i hi).hasSum)).tsum_eq

private theorem mul_summable {I : Type*} (f v : I → ℝ)
    (hf : (Function.support f).Finite) : Summable (fun x => f x * v x) := by
  apply summable_of_hasFiniteSupport
  exact hf.subset fun x hx => left_ne_zero_of_mul hx

private theorem edge_summable (f : Lattice → ℝ) (hf : (Function.support f).Finite)
    (v : Edge → ℝ) : Summable (fun e => f e.1 * v e) := by
  apply summable_of_hasFiniteSupport
  refine (hf.prod (Set.finite_univ : (Set.univ : Set (Fin 2)).Finite)).subset ?_
  intro e he
  exact ⟨left_ne_zero_of_mul he, Set.mem_univ _⟩

private def edgeShift : Edge ≃ Edge where
  toFun e := (e.1 + unitStep e.2, e.2)
  invFun e := (e.1 - unitStep e.2, e.2)
  left_inv e := by simp
  right_inv e := by simp

/-- The gradient and divergence are adjoints on finitely supported scalar tests. -/
theorem grad_div_adjoint (f : Lattice → ℝ) (hf : (Function.support f).Finite)
    (v : Edge → ℝ) :
    (∑' e, grad f e * v e) = ∑' x, f x * div v x := by
  let w : Edge → ℝ := fun e => v (edgeShift.symm e)
  have h₁ : Summable (fun e : Edge => f (e.1 + unitStep e.2) * v e) := by
    simpa [Function.comp_def, w, edgeShift] using
      (edge_summable f hf w).comp_injective edgeShift.injective
  have h₂ := edge_summable f hf v
  have he : (∑' e, f (e.1 + unitStep e.2) * v e) = ∑' e, f e.1 * w e := by
    simpa [w, edgeShift] using edgeShift.tsum_eq (fun e => f e.1 * w e)
  simp only [grad, sub_mul, h₁.tsum_sub h₂, he]
  rw [← (edge_summable f hf w).tsum_sub h₂]
  have h₃ := (edge_summable f hf w).sub h₂
  rw [h₃.tsum_prod]
  simp only [tsum_fintype, ← mul_sub, ← Finset.mul_sum, w, edgeShift, div]
  rfl

/-- Entrywise double divergence implies the weak divergence-form identity. -/
theorem divergence_of_double (D : Lattice → Lattice → ℝ) (B : Edge → Edge → ℝ)
    (hD : ∀ x y, D x y = div (fun e => div (B e) y) x) :
    DivergenceForm D B := by
  intro f h hf hh
  have he (e : Edge) : (∑' e', B e e' * grad h e') =
      ∑' y, h y * div (B e) y := by
    simpa only [mul_comm] using grad_div_adjoint h hh (B e)
  simp_rw [he, grad_div_adjoint f hf]
  congr 1
  funext x
  congr 1
  simp only [hD]
  change (∑' y, (∑ j, (div (B (x - unitStep j, j)) y - div (B (x, j)) y)) * h y) = _
  simp only [Finset.sum_mul, sub_mul]
  rw [tsum_sum_finite]
  · apply Finset.sum_congr rfl
    intro j _
    have ha := mul_summable h (fun y => div (B (x - unitStep j, j)) y) hh
    have hb := mul_summable h (fun y => div (B (x, j)) y) hh
    change (∑' y, (div (B (x - unitStep j, j)) y * h y -
      div (B (x, j)) y * h y)) = _
    simpa only [mul_comm] using ha.tsum_sub hb
  · intro j _
    have ha := mul_summable h (fun y => div (B (x - unitStep j, j)) y) hh
    have hb := mul_summable h (fun y => div (B (x, j)) y) hh
    simpa only [mul_comm] using ha.sub hb

end SigmaModel.CutDiv

