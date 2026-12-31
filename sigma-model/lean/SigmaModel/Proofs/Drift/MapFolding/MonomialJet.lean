module

public import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Labelled monomial derivatives for `DriftMapFolding`

L2264–L2271 and L2435. At zero each outer direction occupies its own
label in a Gaussian monomial. A surviving term uses every outer label.
-/

public section

namespace SigmaModel.DriftMapFold

theorem monomial_jet {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype J] [instJ : DecidableEq J] (L : J → E →L[ℝ] ℝ) (m : ℕ) (w : Fin m → E) :
    open Classical in
    iteratedFDeriv ℝ m (fun v => ∏ j, L j v) 0 w =
      ∑ e : Fin m ↪ J, ∏ j, if h : j ∈ Set.range e then
        L j (w (e.toEquivRange.symm ⟨j, h⟩)) else 0 := by
  classical
  let A := ContinuousMultilinearMap.mkPiAlgebra ℝ J ℝ
  let B := ContinuousLinearMap.pi L
  change iteratedFDeriv ℝ m (A ∘ B) 0 w = _
  rw [B.iteratedFDeriv_comp_right A.contDiff _ (n := (m : WithTop ℕ∞)) le_rfl,
    B.map_zero, A.iteratedFDeriv_eq]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.iteratedFDeriv, sum_apply,
    ContinuousMultilinearMap.iteratedFDerivComponent_apply]
  congr 1
  funext e
  unfold A
  rw [ContinuousMultilinearMap.mkPiAlgebra_apply]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j ∈ Set.range e
  · simp only [h, dite_true, B, ContinuousLinearMap.pi_apply]
    have he (d₁ d₂ : DecidableEq J) :
        (@Function.Embedding.toEquivRange (Fin m) J _ d₁ e).symm ⟨j, h⟩ =
          (@Function.Embedding.toEquivRange (Fin m) J _ d₂ e).symm ⟨j, h⟩ := by
      rw [show d₁ = d₂ from Subsingleton.elim _ _]
    exact congrArg (fun k => L j (w k)) (he _ _)
  · simp [h]

/-- At alignment a homogeneous monomial contributes only at its own degree. -/
theorem monomial_jet_eq_zero_of_ne_card {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J]
    (L : J → E →L[ℝ] ℝ) (m : ℕ) (h : m ≠ Fintype.card J) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => ∏ j, L j v) 0 w = 0 := by
  classical
  rw [monomial_jet]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hn : ¬ Function.Surjective e := by
    intro hs
    have hc := Fintype.card_congr (Equiv.ofBijective e ⟨e.injective, hs⟩)
    exact h (by simpa using hc)
  obtain ⟨j, hj⟩ := not_forall.mp hn
  have hr : j ∉ Set.range e := hj
  exact Finset.prod_eq_zero (Finset.mem_univ j) (dite_eq_right hr)

/-- At full degree each assignment is a bijection, and the product can be
indexed by the outer directions. -/
theorem monomial_jet_outer_product {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J]
    (L : J → E →L[ℝ] ℝ) (m : ℕ) (hm : m = Fintype.card J) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => ∏ j, L j v) 0 w =
      ∑ e : Fin m ↪ J, ∏ i, L (e i) (w i) := by
  classical
  rw [monomial_jet]
  refine Finset.sum_congr rfl fun e _ => ?_
  let σ := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨e.injective, (Fintype.card_fin m).trans hm⟩)
  let f (j : J) := if h : j ∈ Set.range e then
    L j (w (e.toEquivRange.symm ⟨j, h⟩)) else 0
  change (∏ j, f j) = _
  rw [← σ.prod_comp f]
  refine Finset.prod_congr rfl fun i _ => ?_
  change f (e i) = _
  have hi : e i ∈ Set.range e := ⟨i, rfl⟩
  dsimp only [f]
  rw [dite_eq_left hi]
  have he : (⟨e i, hi⟩ : Set.range e) = e.toEquivRange i := rfl
  rw [he, Equiv.symm_apply_apply]

end SigmaModel.DriftMapFold

