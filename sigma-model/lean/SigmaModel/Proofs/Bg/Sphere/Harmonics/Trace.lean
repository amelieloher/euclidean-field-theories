module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Defs

/-!
# Tensor contraction

A sum with two equal indices vanishes against a traceless tensor when the
remaining factor is independent of those indices, as used at L3381 and L7811.
-/

public section

namespace SigmaModel.Bg.Harmonics

open Finset

private abbrev OtherSlots {l : ℕ} (a b : Fin l) := {d : Fin l // d ≠ a ∧ d ≠ b}

private def splitSlots {l : ℕ} (a b : Fin l) (hab : a ≠ b) (β : Type) :
    (Fin l → β) ≃ β × β × (OtherSlots a b → β) where
  toFun i := (i a, i b, fun d => i d)
  invFun x d := if ha : d = a then x.1 else if hb : d = b then x.2.1 else x.2.2 ⟨d, ha, hb⟩
  left_inv i := by
    funext d
    by_cases ha : d = a
    · simp [ha]
    by_cases hb : d = b
    · simp [hb, hab.symm]
    · simp [ha, hb]
  right_inv x := by
    change (_, _, _) = x
    rcases x with ⟨j, k, f⟩
    congr
    · simp
    · simp [hab.symm]
    · funext d
      simp [d.property.1, d.property.2]

theorem sum_eq_zero_of_trace {n l : ℕ} (T : SpinTensor n l) (hT : T ∈ symTraceless n l)
    {a b : Fin l} (hab : a ≠ b) (f : (Fin l → Fin n) → ℝ)
    (hf : ∀ i j, (∀ d, d ≠ a → d ≠ b → i d = j d) → f i = f j) :
    (∑ i, if i a = i b then T i * f i else 0) = 0 := by
  classical
  let e := splitSlots a b hab (Fin n)
  have hEval (x : Fin n × Fin n × (OtherSlots a b → Fin n)) (d : Fin l) :
      e.symm x d =
        if ha : d = a then x.1 else if hb : d = b then x.2.1 else x.2.2 ⟨d, ha, hb⟩ := rfl
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  simp only [hEval (d := a), hEval (d := b), hab.symm, dite_true, dite_false]
  rw [show (∑ j : Fin n, ∑ k : Fin n, ∑ p : OtherSlots a b → Fin n,
      if j = k then T (e.symm (j, k, p)) * f (e.symm (j, k, p)) else 0) =
      ∑ j : Fin n, ∑ p : OtherSlots a b → Fin n,
        T (e.symm (j, j, p)) * f (e.symm (j, j, p)) by
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ => by simp]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun p _ => ?_
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨k⟩⟩
  · exact Fintype.sum_empty _
  let i := e.symm (k, k, p)
  have hweight (j : Fin n) : f (e.symm (j, j, p)) = f i := by
    apply hf
    intro d ha hb
    simp [i, hEval, ha, hb]
  have hindex (j : Fin n) :
      e.symm (j, j, p) = Function.update (Function.update i a j) b j := by
    funext d
    by_cases ha : d = a
    · simp [ha, hEval, hab]
    by_cases hb : d = b
    · simp [hb, hEval, hab.symm]
    · simp [ha, hb, hEval, i]
  simp_rw [hweight, hindex]
  rw [← sum_mul, hT.2 a b hab i, zero_mul]

end SigmaModel.Bg.Harmonics
