module

public import SigmaModel.Statements.Lift.Copy

/-!
# Backwards evaluation of lift products

The fields satisfy the one-step relations of L4138 and L4158–L4162.
-/

public section

namespace SigmaModel.LiftCopyProof

open scoped Matrix

noncomputable section

variable {X : TorusChain} {n : ℕ}
  (V : ∀ j, Matrix (LiftLabel (X.Grp j) n) (LiftLabel (X.Grp (j + 1)) n) ℝ)

/-- A terminal field extends to a family satisfying all earlier one-step relations. -/
theorem exists_fields (k : ℕ) (v : LiftLabel (X.Grp k) n → ℝ) :
    ∃ B : ∀ j, LiftLabel (X.Grp j) n → ℝ,
      B k = v ∧ ∀ j < k, B j = V j *ᵥ B (j + 1) := by
  let P (i : ℕ) := ∃ B : ∀ j, LiftLabel (X.Grp j) n → ℝ,
    B k = v ∧ ∀ j, i ≤ j → j < k → B j = V j *ᵥ B (j + 1)
  have h : P k := by
    refine ⟨Function.update (fun _ _ => 0) k v, Function.update_self .., ?_⟩
    intro j hj hj'
    omega
  have h' : P 0 := Nat.decreasingInduction' (fun i hi _ ih => by
    obtain ⟨B, hk, hB⟩ := ih
    refine ⟨Function.update B i (V i *ᵥ B (i+1)), ?_, ?_⟩
    · rw [Function.update_of_ne (by omega : k ≠ i), hk]
    · intro j hij hj
      by_cases he : j = i
      · subst j
        rw [Function.update_self, Function.update_of_ne (by omega : i+1 ≠ i)]
      · rw [Function.update_of_ne he, Function.update_of_ne (by omega : j+1 ≠ i)]
        exact hB j (by omega) hj) (Nat.zero_le k) h
  obtain ⟨B, hk, hB⟩ := h'
  exact ⟨B, hk, fun j hj => hB j (Nat.zero_le j) hj⟩

/-- The ordinary forward product evaluates to the backwards field. -/
theorem product_field {k : ℕ} (B : ∀ j, LiftLabel (X.Grp j) n → ℝ)
    (hB : ∀ j < k, B j = V j *ᵥ B (j + 1)) (i m : ℕ) (hm : i + m ≤ k) :
    X.liftProduct V i m *ᵥ B (i + m) = B i := by
  classical
  induction m with
  | zero => simp [TorusChain.liftProduct]
  | succ m ih =>
    rw [TorusChain.liftProduct, ← Matrix.mulVec_mulVec]
    change X.liftProduct V i m *ᵥ (V (i+m) *ᵥ B ((i+m)+1)) = B i
    rw [← hB (i+m) (by omega)]
    exact ih (by omega)

private theorem field_cast (B : ∀ j, LiftLabel (X.Grp j) n → ℝ)
    {j l : ℕ} (h : j = l) (y : LiftLabel (X.Grp j) n) :
    B l (cast (congrArg (fun t => LiftLabel (X.Grp t) n) h) y) = B j y := by
  subst l
  rfl

/-- Copying one step reads the parent field in the same plane. -/
theorem copy_field (g : ℕ → StepGrid) (i : ℕ) (B : LiftLabel (X.Grp (i+1)) n → ℝ)
    (x : LiftLabel (X.Grp i) n) :
    (X.liftCopy g i 1 *ᵥ B) x = B ((X.per i).blockOf (g i) (X.per (i+1)) x.1, x.2) := by
  classical
  let p := ((X.per i).blockOf (g i) (X.per (i+1)) x.1, x.2)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single p]
  · simp [p, TorusChain.liftCopy, liftPlaneKernel, TorusChain.liftAncestor,
      ancestor, Periods.blockOf]
  · intro y _ hy
    by_cases ht : x.2 = y.2
    · have hs : p.1 ≠ y.1 := by
        intro hs
        exact hy (Prod.ext hs.symm ht.symm)
      simp [TorusChain.liftCopy, liftPlaneKernel, ht, TorusChain.liftAncestor,
        ancestor, Periods.blockOf, p] at hs ⊢
      exact fun he => (hs he).elim
    · simp [TorusChain.liftCopy, liftPlaneKernel, ht]
  · simp

/-- The tail copy evaluates to the parent of the next field. -/
theorem tail_field (g : ℕ → StepGrid) {k : ℕ}
    (B : ∀ j, LiftLabel (X.Grp j) n → ℝ)
    (hB : ∀ j < k, B j = V j *ᵥ B (j + 1)) (i m : ℕ)
    (hm : i + (m + 1) ≤ k) (x : LiftLabel (X.Grp i) n) :
    (X.liftTailCopy g V i m *ᵥ B (i + (m+1))) x =
      B (i+1) ((X.per i).blockOf (g i) (X.per (i+1)) x.1, x.2) := by
  let h : i + (m+1) = (i+1)+m := by omega
  let e := Equiv.cast (congrArg (fun j => LiftLabel (X.Grp j) n) h)
  let M := X.liftCopy g i 1 * X.liftProduct V (i+1) m
  have he : (X.liftTailCopy g V i m *ᵥ B (i+(m+1))) x =
      (M *ᵥ B ((i+1)+m)) x := by
    change (∑ y, M x (e y) * B (i+(m+1)) y) = _
    simp only [← field_cast B h]
    exact e.sum_comp (fun y => M x y * B ((i+1)+m) y)
  rw [he]
  change ( (X.liftCopy g i 1 * X.liftProduct V (i+1) m) *ᵥ B ((i+1)+m)) x = _
  rw [← Matrix.mulVec_mulVec, product_field V B hB (i+1) m (by omega)]
  exact copy_field g i (B (i+1)) x

end
end SigmaModel.LiftCopyProof
