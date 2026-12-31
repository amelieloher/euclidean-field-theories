module

public import SigmaModel.Statements.Cost.LiftLabels
public import SigmaModel.Proofs.Lift.Products.Products
public import SigmaModel.Proofs.Lift.CopySupport.Geometry
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Lift.Products.Measurability

/-! The one-label lift telescope, L4915. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.CostLiftOne

noncomputable section

variable {n J L : ℕ} [NeZero L] {X : TorusChain}

/-- The copied field on microscopic rotation labels. -/
def readCopy (g : ℕ → StepGrid) (i : ℕ) (A : LiftLabel (X.Grp i) n → ℝ) :
    LiftLabel (X.Grp 0) n → ℝ :=
  fun x => A (cast (congrArg X.Grp (Nat.zero_add i)) (X.liftAncestor g 0 i x.1), x.2)

/-- The parent copy on rotation labels. -/
def readParent (g : ℕ → StepGrid) (i : ℕ) (A : LiftLabel (X.Grp (i+1)) n → ℝ) :
    LiftLabel (X.Grp i) n → ℝ :=
  fun x => A ((X.per i).blockOf (g i) (X.per (i+1)) x.1, x.2)

theorem copy_step (g : ℕ → StepGrid) (i : ℕ)
    (hg : (g i).IsLawful) (hc : (X.per i).IsCoarse (g i) (X.per (i+1)))
    (A : LiftLabel (X.Grp (i+1)) n → ℝ) :
    readCopy g i (readParent g i A) = readCopy g (i+1) A := by
  funext x
  unfold readCopy readParent
  have hc' : (X.per (0+i)).IsCoarse (g (0+i)) (X.per (0+i+1)) := by
    rwa [Nat.zero_add]
  have h := Tools.liftAncestor_succ X g 0 i
    (by simpa using hg) hc' x.1
  -- transport the equality of indices
  have he (a b : ℕ) (e : a = b) (z : X.Grp a) :
      cast (congrArg X.Grp (congrArg (fun j => j+1) e))
        ((X.per a).blockOf (g a) (X.per (a+1)) z) =
      (X.per b).blockOf (g b) (X.per (b+1)) (cast (congrArg X.Grp e) z) := by
    subst b
    rfl
  have h' := congrArg (cast (congrArg X.Grp (Nat.zero_add (i+1)))) h
  rw [h']
  congr 1
  apply Prod.ext
  · exact (he (0+i) i (Nat.zero_add i) (X.liftAncestor g 0 i x.1)).symm
  · rfl

theorem readCopy_zero (g : ℕ → StepGrid) (A : LiftLabel (X.Grp 0) n → ℝ) :
    readCopy g 0 A = A := by
  funext x
  simp [readCopy, TorusChain.liftAncestor, ancestor, Periods.proj_lift]

theorem copy_apply (g : ℕ → StepGrid) (i : ℕ)
    (A : LiftLabel (X.Grp i) n → ℝ) :
    X.liftCopy g 0 i *ᵥ
        (fun a => A (cast (congrArg X.Grp (Nat.zero_add i)) a.1, a.2)) =
      readCopy g i A := by
  classical
  funext x
  simp only [Matrix.mulVec, dotProduct, TorusChain.liftCopy, liftPlaneKernel,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (X.liftAncestor g 0 i x.1, x.2)]
  · simp [readCopy]
  · rintro ⟨y, τ⟩ _ hne
    by_cases ht : x.2 = τ
    · subst τ
      have h : X.liftAncestor g 0 i x.1 ≠ y := fun h => hne (by rw [h])
      simp [h]
    · simp [ht]
  · simp

theorem pinProduct_depth (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    (i m : ℕ) : X.pinProduct D i (i+m) q = X.liftHistoryProduct D i m q := by
  classical
  have haux (a b : ℕ) (e : a = b) (x : LiftLabel (X.Grp i) n)
      (y : LiftLabel (X.Grp (i+b)) n) :
      X.liftHistoryProduct D i a q x
          (cast (congrArg (fun j => LiftLabel (X.Grp (i+j)) n) e.symm) y) =
        X.liftHistoryProduct D i b q x y := by
    subst b
    rfl
  cases m with
  | zero =>
    rw [TorusChain.pinProduct, dite_eq_left (show i = i + 0 by omega)]
    rfl
  | succ m =>
    rw [TorusChain.pinProduct, dite_eq_right (by omega), dite_eq_left (by omega)]
    ext x y
    exact haux _ _ (by omega) x y

theorem pinProduct_first (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    {i k : ℕ} (hik : i < k) :
    X.pinProduct D i k q =
      X.liftHistoryStep D q i * X.pinProduct D (i+1) k q := by
  obtain ⟨m, rfl⟩ : ∃ m, k = i + (m+1) := ⟨k-i-1, by omega⟩
  have h := LiftProducts.proof n X (X.liftHistoryStep D q) i 1 m
  have he : i + (m+1) = (i+1)+m := by omega
  have htail := pinProduct_depth D q (i+1) m
  have hmain := pinProduct_depth D q i (m+1)
  rw [hmain]
  have haux (k' : ℕ) (e : i+1+m = k') :
      X.pinProduct D (i+1) k' q =
        (X.liftHistoryProduct D (i+1) m q).submatrix id
          (cast (congrArg (fun j => LiftLabel (X.Grp j) n) e.symm)) := by
    subst k'
    exact htail
  rw [haux _ he.symm]
  simp only [TorusChain.liftHistoryProduct] at *
  have hstep : X.liftProduct (X.liftHistoryStep D q) i 1 =
      X.liftHistoryStep D q i := by
    simp [TorusChain.liftProduct]
  rw [hstep] at h
  -- Move the column cast outside the multiplication.
  ext a b
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have hh := congrFun (congrFun h a)
    (cast (congrArg (fun j => LiftLabel (X.Grp j) n) he) b)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at hh
  have htransport (a' b' : ℕ) (e : a' = b')
      (y : LiftLabel (X.Grp (i+b')) n) :
      X.liftProduct (X.liftHistoryStep D q) i a' a
          (cast (congrArg (fun j => LiftLabel (X.Grp (i+j)) n) e.symm) y) =
        X.liftProduct (X.liftHistoryStep D q) i b' a y := by
    subst b'
    rfl
  rw [cast_cast] at hh
  exact (htransport (1+m) (m+1) (by omega) b).symm.trans hh.symm

/-- Absolute-level array obtained by lifting the input. -/
def lifted (D : ℕ → LiftStepData n L) (k : ℕ)
    (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ)
    (i : ℕ) (a : LiftLabel (X.Grp i) n) (q : X.LocHistory J n) : ℝ :=
  (X.pinProduct D i k q *ᵥ (fun b => F b q)) a

/-- Difference between a lift and a parent copy at one level of the telescope. -/
def delta (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (k : ℕ)
    (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ)
    (i : ℕ) (a : LiftLabel (X.Grp i) n) (q : X.LocHistory J n) : ℝ :=
  lifted D k F i a q - readParent g i (fun b => lifted D k F (i+1) b q) a

theorem lifted_top (D : ℕ → LiftStepData n L) (k : ℕ)
    (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ) (q : X.LocHistory J n) :
    (fun a => lifted D k F k a q) = fun a => F a q := by
  classical
  have h := pinProduct_depth D q k 0
  simp only [Nat.add_zero] at h
  ext a
  simp [lifted, h, TorusChain.liftHistoryProduct, TorusChain.liftProduct]

theorem lifted_step (D : ℕ → LiftStepData n L) {k i : ℕ} (hi : i < k)
    (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ) (q : X.LocHistory J n)
    (a : LiftLabel (X.Grp i) n) :
    lifted D k F i a q =
      ∑ b, X.liftHistoryStep D q i a b * lifted D k F (i+1) b q := by
  simp only [lifted, pinProduct_first D q hi, ← Matrix.mulVec_mulVec]
  rfl

theorem lifted_copy_telescope (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (k : ℕ)
    (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ)
    (hg : ∀ i < k, (g i).IsLawful) (hc : X.IsCompatible g k) (q : X.LocHistory J n) :
    (fun a => lifted D k F 0 a q) =
      readCopy g k (fun a => F a q) +
        ∑ i : Fin k, readCopy g i (fun a => delta D g k F i a q) := by
  classical
  let a (i : ℕ) := readCopy g i (fun x => lifted D k F i x q)
  have hs (i : Fin k) : readCopy g i (fun x => delta D g k F i x q) = a i - a (i+1) := by
    have hcopy := copy_step g i (hg i i.isLt) (hc i i.isLt)
      (fun x => lifted D k F (i+1) x q)
    dsimp only [a]
    rw [← hcopy]
    rfl
  simp_rw [hs]
  rw [Fin.sum_univ_eq_sum_range (fun i => a i - a (i+1))]
  have htel : ∀ j : ℕ, a 0 = a j + ∑ i ∈ Finset.range j, (a i - a (i+1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih]; abel
  have h0 : a 0 = fun x => lifted D k F 0 x q := readCopy_zero _ _
  have hk : a k = readCopy g k (fun x => F x q) := by
    unfold a
    rw [lifted_top]
  rw [← h0, ← hk]
  exact htel k

end

end SigmaModel.CostLiftOne
