module

public import SigmaModel.Proofs.Cost.LiftOne.Fields
public import SigmaModel.Proofs.Cost.FixedRotation.RotationAlgebra

/-! The coarser-side copy telescope of CostFixedRotation, L4953–L4957. -/

@[expose] public section

open scoped Matrix
namespace SigmaModel.CostFixedRotation

open CostLiftOne

variable {X : TorusChain} {n J L : ℕ} [NeZero L]

/-- Copy from the stopping level to any earlier level. -/
noncomputable def copyAt (g : ℕ → StepGrid) (k : ℕ)
    (F : LiftLabel (X.Grp k) n → ℝ) (i : ℕ) : LiftLabel (X.Grp i) n → ℝ :=
  if h : i ≤ k then
    fun a => F (cast (congrArg X.Grp (Nat.add_sub_of_le h)) (X.liftAncestor g i (k-i) a.1), a.2)
  else 0

theorem copyAt_top (g : ℕ → StepGrid) (k : ℕ) (F : LiftLabel (X.Grp k) n → ℝ) :
    copyAt g k F k = F := by
  ext a
  unfold copyAt
  rw [dite_eq_left le_rfl]
  have he (m : ℕ) (hm : m = 0) (hc : k+m = k) :
      cast (congrArg X.Grp hc) (X.liftAncestor g k m a.1) = a.1 := by
    subst m
    simp [TorusChain.liftAncestor, ancestor, Periods.proj_lift]
  rw [he _ (Nat.sub_self _) (Nat.add_sub_of_le le_rfl)]

theorem copyAt_zero (g : ℕ → StepGrid) (k : ℕ) (F : LiftLabel (X.Grp k) n → ℝ) :
    copyAt g k F 0 = readCopy g k F := by
  rw [← copy_apply]
  classical
  ext a
  simp only [Matrix.mulVec, dotProduct, TorusChain.liftCopy, liftPlaneKernel, Matrix.of_apply]
  rw [Finset.sum_eq_single (X.liftAncestor g 0 k a.1, a.2)]
  · simp [copyAt]
  · rintro ⟨y, τ⟩ _ hne
    by_cases ht : a.2 = τ
    · subst τ
      have h : X.liftAncestor g 0 k a.1 ≠ y := fun h => hne (by rw [h])
      simp [h]
    · simp [ht]
  · simp

theorem copyAt_depth (g : ℕ → StepGrid) (i h : ℕ)
    (F : LiftLabel (X.Grp (i+h)) n → ℝ) (a : LiftLabel (X.Grp i) n) :
    copyAt g (i+h) F i a = F (X.liftAncestor g i h a.1, a.2) := by
  unfold copyAt
  rw [dite_eq_left (by omega : i ≤ i+h)]
  have he (m : ℕ) (hm : m = h) (hc : i+m = i+h) :
      cast (congrArg X.Grp hc) (X.liftAncestor g i m a.1) =
        X.liftAncestor g i h a.1 := by
    subst m
    rfl
  rw [he _ (by omega) (Nat.add_sub_of_le (by omega : i ≤ i+h))]

omit [NeZero L] in
theorem copyAt_parent {φ : ℝ → ℝ} {J : ℕ} (hL : 0 < L)
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) J)
    (g : ℕ → StepGrid) (hg : g = fun _ => ordinaryGrid φ L)
    (i h : ℕ) (hk : i+1+h ≤ J)
    (F : LiftLabel (X.Grp (i+1+h)) n → ℝ) (a : LiftLabel (X.Grp i) n) :
    copyAt g (i+1+h) F i a =
      copyAt g (i+1+h) F (i+1) (X.liftAncestor g i 1 a.1, a.2) := by
  subst g
  rw [copyAt_depth]
  let g : ℕ → StepGrid := fun _ => ordinaryGrid φ L
  have he (k m : ℕ) (e : i+m = k) (A : LiftLabel (X.Grp k) n → ℝ) :
      copyAt g k A i a = A (cast (congrArg X.Grp e) (X.liftAncestor g i m a.1), a.2) := by
    subst k
    exact copyAt_depth g i m A a
  rw [he _ (1+h) (by omega)]
  apply congrArg F
  apply Prod.ext
  · change cast _ (X.liftAncestor g i (1+h) a.1) =
      X.liftAncestor g (i+1) h (X.liftAncestor g i 1 a.1)
    have hcast (k k' : ℕ) (e : k = k') (z : Lattice) :
      cast (congrArg X.Grp e) ((X.per k).proj z) = (X.per k').proj z := by
      subst k'
      rfl
    conv_lhs => rw [← (X.per i).proj_lift a.1]
    conv_rhs => rw [← (X.per i).proj_lift a.1]
    rw [LiftBandFine.ancestor_project hL hX i (1+h) (by omega),
      LiftBandFine.ancestor_project hL hX i 1 (by omega),
      LiftBandFine.ancestor_project hL hX (i+1) h hk, hcast,
      LiftBandFine.ancestor_add]
    omega
  · rfl

theorem pinProduct_last (D : ℕ → LiftStepData n L) (q : X.LocHistory J n) (i : ℕ) :
    X.pinProduct D 0 (i+1) q =
      X.pinProduct D 0 i q * X.liftHistoryStep D q i := by
  have h (l m : ℕ) : X.pinProduct D l (l+(m+1)) q =
      X.pinProduct D l (l+m) q * X.liftHistoryStep D q (l+m) := by
    rw [pinProduct_depth D q l (m+1), pinProduct_depth D q l m]
    rfl
  have he (l m k : ℕ) (e : l+m = k) :
      X.pinProduct D l (k+1) q =
        X.pinProduct D l k q * X.liftHistoryStep D q k := by
    subst k
    exact h l m
  exact he 0 i i (Nat.zero_add i)

/-- One-step defect, with the same orientation as the paper. -/
noncomputable def copyDefect (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (k : ℕ)
    (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ) (i : ℕ)
    (q : X.LocHistory J n) : LiftLabel (X.Grp i) n → ℝ :=
  copyAt g k (fun a => F a q) i -
    X.liftHistoryStep D q i *ᵥ copyAt g k (fun a => F a q) (i+1)

theorem copy_telescope (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (k : ℕ)
    (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ) (q : X.LocHistory J n) :
    readCopy g k (fun a => F a q) =
      X.pinProduct D 0 k q *ᵥ (fun a => F a q) +
        ∑ i : Fin k, X.pinProduct D 0 i q *ᵥ copyDefect D g k F i q := by
  classical
  let A (i : ℕ) := X.pinProduct D 0 i q *ᵥ copyAt g k (fun a => F a q) i
  have hs (i : ℕ) : X.pinProduct D 0 i q *ᵥ copyDefect D g k F i q = A i - A (i+1) := by
    simp only [copyDefect, Matrix.mulVec_sub, Matrix.mulVec_mulVec, A, pinProduct_last]
  have hsum : ∀ j : ℕ, A 0 = A j + ∑ i ∈ Finset.range j, (A i - A (i+1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih]; abel
  simp_rw [hs]
  rw [Fin.sum_univ_eq_sum_range (fun i => A i - A (i+1))]
  have h0 : A 0 = readCopy g k (fun a => F a q) := by
    change X.pinProduct D 0 0 q *ᵥ _ = _
    classical
    have he : X.pinProduct D 0 0 q = 1 := by
      ext a b
      rfl
    rw [he, Matrix.one_mulVec, copyAt_zero]
  have hk : A k = X.pinProduct D 0 k q *ᵥ (fun a => F a q) := by
    simp [A, copyAt_top]
  rw [← h0, ← hk]
  exact hsum k

end SigmaModel.CostFixedRotation
