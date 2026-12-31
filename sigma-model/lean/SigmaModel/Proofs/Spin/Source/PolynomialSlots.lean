module

public import SigmaModel.Statements.Spin.Pairings
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Deterministic legs in Wick polynomials
L3489. Differentiating a monomial replaces one factor by the prescribed
mean velocity. Tagging each slot lets the same weighted pairing bound be
used for these derivatives, with zero covariance on deterministic legs.
-/

public section

namespace SigmaModel.SpinSource

/-- The derivative along an affine line is the sum of monomials with one replaced leg. -/
theorem wickEval_affine_derivative {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (z h : I → ℝ) :
    HasDerivAt (fun t : ℝ => spinWickEval A (z + t • h))
      (∑ v, A v * ∑ k : Fin m, h (v k) * ∏ i ∈ Finset.univ.erase k, z (v i)) 0 := by
  classical
  have H (i : I) : HasDerivAt (fun t : ℝ => z i + t * h i) (h i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (z i)
  have hprod (v : Fin m → I) : HasDerivAt (fun t : ℝ => ∏ i, (z (v i) + t * h (v i)))
      (∑ k : Fin m, h (v k) * ∏ i ∈ Finset.univ.erase k, z (v i)) 0 := by
    have hh := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => H (v i))
    simpa [mul_comm] using hh
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun v _ => (hprod v).const_mul (A v))
  simpa only [spinWickEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hh

/-- Insert deterministic tags in specified slots. Both the anchored and incident coefficient
budgets are preserved, with the distance inherited from the original coordinates. -/
theorem wickEval_tagged {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {m : ℕ} (A : (Fin m → I) → ℝ) (tag : Fin m → J)
    (d : I → I → ℝ) (η : ℝ) :
    ∃ B : (Fin m → I × J) → ℝ,
      (∀ z : I × J → ℝ, spinWickEval B z = ∑ v, A v * ∏ i, z (v i, tag i)) ∧
      (∀ o : I × J, spinWickAnchor (fun x y => d x.1 y.1) η o B =
        spinWickAnchor d η o.1 A) ∧
      (∀ o : I × J, spinWickIncident (fun x y => d x.1 y.1) η o B ≤
        spinWickIncident d η o.1 A) := by
  classical
  let lift : (Fin m → I) ↪ (Fin m → I × J) :=
    ⟨fun v i => (v i, tag i), fun v w h => funext fun i => congrArg Prod.fst (congrFun h i)⟩
  let B : (Fin m → I × J) → ℝ := fun v =>
    if ∀ i, (v i).2 = tag i then A (fun i => (v i).1) else 0
  have hB (v : Fin m → I) : B (lift v) = A v := by
    change (if ∀ i, (v i, tag i).2 = tag i then A (fun i => (v i, tag i).1) else 0) = A v
    simp
  have hout (v : Fin m → I × J) (hv : v ∉ Finset.univ.map lift) : B v = 0 := by
    unfold B
    split_ifs with h
    · exfalso
      apply hv
      apply Finset.mem_map.mpr
      refine ⟨fun i => (v i).1, Finset.mem_univ _, funext fun i => ?_⟩
      exact Prod.ext rfl (h i).symm
    · rfl
  have hsum (F : (Fin m → I × J) → ℝ) :
      (∑ v, B v * F v) = ∑ v, A v * F (lift v) := by
    calc
      _ = ∑ v ∈ Finset.univ.map lift, B v * F v :=
        (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
          rw [hout v hv, zero_mul])).symm
      _ = _ := by rw [Finset.sum_map]; simp_rw [hB]
  have habs (F : (Fin m → I × J) → ℝ) :
      (∑ v, |B v| * F v) = ∑ v, |A v| * F (lift v) := by
    calc
      _ = ∑ v ∈ Finset.univ.map lift, |B v| * F v :=
        (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
          rw [hout v hv, abs_zero, zero_mul])).symm
      _ = _ := by rw [Finset.sum_map]; simp_rw [hB]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro z
    exact hsum (fun v => ∏ i, z (v i))
  · intro o
    exact habs (fun v => Real.exp (η * ∑ i, d o.1 (v i).1))
  · intro o
    unfold spinWickIncident
    rw [Finset.sum_filter, Finset.sum_filter]
    have hx (v : Fin m → I × J) :
        (if ∃ i, v i = o then |B v| * Real.exp (η * ∑ i, d o.1 (v i).1) else 0) =
          |B v| * (if ∃ i, v i = o then Real.exp (η * ∑ i, d o.1 (v i).1) else 0) := by
      split <;> simp
    simp_rw [hx]
    rw [habs]
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : ∃ i, lift v i = o
    · have hv' : ∃ i, v i = o.1 := by
        obtain ⟨i, hi⟩ := hv
        exact ⟨i, congrArg Prod.fst hi⟩
      rw [ite_eq_left hv, ite_eq_left hv']
      rfl
    · rw [ite_eq_right hv, mul_zero]
      split <;> positivity

end SigmaModel.SpinSource
