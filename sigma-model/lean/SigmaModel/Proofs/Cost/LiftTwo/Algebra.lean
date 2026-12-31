module

public import SigmaModel.Statements.Cost.LiftLabels
public import SigmaModel.Proofs.Lift.Products.Products
public import SigmaModel.Proofs.Lift.CopySupport.Geometry

/-! Two-label lift algebra for L4804 and L4915. -/

@[expose] public section

open scoped Matrix

namespace SigmaModel.CostLiftTwo

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}

def ancestorLabel (g : ℕ → StepGrid) (i : ℕ) (a : LiftLabel (X.Grp 0) n) :
    LiftLabel (X.Grp i) n :=
  (cast (congrArg X.Grp (Nat.zero_add i)) (X.liftAncestor g 0 i a.1), a.2)

def parentLabel (g : ℕ → StepGrid) (i : ℕ) (a : LiftLabel (X.Grp i) n) :
    LiftLabel (X.Grp (i+1)) n :=
  ((X.per i).blockOf (g i) (X.per (i+1)) a.1, a.2)

theorem ancestorLabel_zero (g : ℕ → StepGrid) (a : LiftLabel (X.Grp 0) n) :
    ancestorLabel g 0 a = a := by
  simp [ancestorLabel, TorusChain.liftAncestor, ancestor, Periods.proj_lift]

theorem ancestorLabel_succ (g : ℕ → StepGrid) (i : ℕ)
    (hg : (g i).IsLawful) (hc : (X.per i).IsCoarse (g i) (X.per (i+1)))
    (a : LiftLabel (X.Grp 0) n) :
    ancestorLabel g (i+1) a = parentLabel g i (ancestorLabel g i a) := by
  unfold ancestorLabel parentLabel
  have hc' : (X.per (0+i)).IsCoarse (g (0+i)) (X.per (0+i+1)) := by
    rwa [Nat.zero_add]
  have h := Tools.liftAncestor_succ X g 0 i (by simpa using hg) hc' a.1
  rw [h]
  congr 1
  have he (j j' : ℕ) (e : j = j') (z : X.Grp j) :
      cast (congrArg X.Grp (congrArg (fun k => k+1) e))
        ((X.per j).blockOf (g j) (X.per (j+1)) z) =
      (X.per j').blockOf (g j') (X.per (j'+1)) (cast (congrArg X.Grp e) z) := by
    subst j'
    rfl
  exact he (0+i) i (Nat.zero_add i) _

/-- Pullback of a matrix along a map of labels. -/
def readTensor {A B : Type*} (f : A → B) (C : Matrix B B ℝ) : Matrix A A ℝ :=
  C.submatrix f f

theorem tensor_entry {A B : Type*} [Fintype B]
    (P : Matrix A B ℝ) (F : Matrix B B ℝ) (a a' : A) :
    liftTensor P F a a' = ∑ b, ∑ b', P a b * P a' b' * F b b' := by
  classical
  simp only [liftTensor, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro b' _
  ring

theorem tensor_alternating {A B : Type*} [Fintype B] (P : Matrix A B ℝ)
    (F : Matrix B B ℝ) (hF : PinAlternating F) :
    PinAlternating (liftTensor P F) := by
  intro a a'
  simp only [tensor_entry, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro b' _
  rw [hF b b']
  ring

theorem tensor_comp {A B C : Type*} [Fintype B] [Fintype C]
    (P : Matrix A B ℝ) (Q : Matrix B C ℝ) (F : Matrix C C ℝ) :
    liftTensor (P * Q) F = liftTensor P (liftTensor Q F) := by
  simp only [liftTensor, Matrix.transpose_mul, Matrix.mul_assoc]

theorem tensor_read {A B : Type*} [Fintype B] [DecidableEq B]
    (f : A → B) (F : Matrix B B ℝ) :
    liftTensor (Matrix.of fun a b => if f a = b then 1 else 0) F = readTensor f F := by
  ext a a'
  simp [tensor_entry, readTensor]

private theorem transport_depth {A : Type*} {B : ℕ → Type*} {i : ℕ}
    (P : ∀ j, Matrix A (B (i+j)) ℝ) {m m' : ℕ} (e : m = m') :
    (P m).submatrix id (cast (congrArg B (congrArg (fun j => i+j) e.symm))) =
      P m' := by
  subst m'
  rfl

theorem pinProduct_depth (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    (i m : ℕ) : X.pinProduct D i (i+m) q = X.liftHistoryProduct D i m q := by
  classical
  cases m with
  | zero =>
    rw [TorusChain.pinProduct, dite_eq_left (Nat.add_zero i).symm]
    rfl
  | succ m =>
    rw [TorusChain.pinProduct, dite_eq_right (by omega), dite_eq_left (by omega)]
    exact transport_depth (B := fun i => LiftLabel (X.Grp i) n) (i := i)
      (fun j => X.liftHistoryProduct D i j q) (by omega)

/-- The first step of an absolute-level product. -/
theorem pinProduct_first (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    {i k : ℕ} (hik : i < k) :
    X.pinProduct D i k q =
      X.liftHistoryStep D q i * X.pinProduct D (i+1) k q := by
  obtain ⟨m, rfl⟩ : ∃ m, k = i + (m+1) := ⟨k-i-1, by omega⟩
  have h := LiftProducts.proof n X (X.liftHistoryStep D q) i 1 m
  have he : i + (m+1) = (i+1)+m := by omega
  have htail := pinProduct_depth D q (i+1) m
  rw [pinProduct_depth]
  have haux (k' : ℕ) (e : i+1+m = k') :
      X.pinProduct D (i+1) k' q =
        (X.liftHistoryProduct D (i+1) m q).submatrix id
          (cast (congrArg (fun j => LiftLabel (X.Grp j) n) e.symm)) := by
    subst k'
    rw [htail]
    rfl
  rw [haux _ he.symm]
  simp only [TorusChain.liftHistoryProduct] at *
  have hstep : X.liftProduct (X.liftHistoryStep D q) i 1 =
      X.liftHistoryStep D q i := by
    simp [TorusChain.liftProduct]
  rw [hstep] at h
  ext a b
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have hh := congrFun (congrFun h a)
    (cast (congrArg (fun j => LiftLabel (X.Grp j) n) he) b)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at hh
  have ht := transport_depth (B := fun i => LiftLabel (X.Grp i) n) (i := i)
    (X.liftProduct (X.liftHistoryStep D q) i)
    (show 1 + m = m + 1 by omega)
  have he' := congrFun (congrFun ht a) b
  simp only [Matrix.submatrix_apply, id_eq] at he'
  have hcast {a b c : ℕ} (e : a = b) (f : b = c)
      (x : LiftLabel (X.Grp a) n) :
      cast (congrArg (fun j => LiftLabel (X.Grp j) n) f)
        (cast (congrArg (fun j => LiftLabel (X.Grp j) n) e) x) =
      cast (congrArg (fun j => LiftLabel (X.Grp j) n) (e.trans f)) x := by
    subst b c
    rfl
  rw [hcast he (Nat.add_assoc i 1 m) b] at hh
  exact he'.symm.trans hh.symm

def lifted (D : ℕ → LiftStepData n L) (k i : ℕ)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (q : X.LocHistory J n) : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ :=
  liftTensor (X.pinProduct D i k q) (F q)

/-- A lift difference at level i, before copying to the microscopic labels. -/
def difference (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (k i : ℕ)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (q : X.LocHistory J n) : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ :=
  lifted D k i F q - readTensor (parentLabel g i) (lifted D k (i+1) F q)

theorem lifted_diag (D : ℕ → LiftStepData n L) (k : ℕ)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (q : X.LocHistory J n) : lifted D k k F q = F q := by
  classical
  have h : X.pinProduct D k k q = 1 := by
    rw [TorusChain.pinProduct, dite_eq_left rfl]
    rfl
  simp [lifted, h, liftTensor]

theorem telescope (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (k : ℕ)
    (hg : ∀ i < k, (g i).IsLawful)
    (hc : X.IsCompatible g k)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (q : X.LocHistory J n) :
    lifted D k 0 F q = readTensor (ancestorLabel g k) (F q) +
      ∑ i : Fin k, readTensor (ancestorLabel g i) (difference D g k i F q) := by
  let A (i : ℕ) := readTensor (ancestorLabel g i) (lifted D k i F q)
  have hd (i : Fin k) : readTensor (ancestorLabel g i) (difference D g k i F q) =
      A i - A (i+1) := by
    ext a b
    simp only [difference, readTensor, Matrix.submatrix_apply, Matrix.sub_apply, A]
    rw [ancestorLabel_succ g i (hg i i.isLt) (hc i i.isLt) a,
      ancestorLabel_succ g i (hg i i.isLt) (hc i i.isLt) b]
  simp_rw [hd]
  have h : ∑ i : Fin k, (A i - A (i+1)) = A 0 - A k := by
    calc
      _ = ∑ i ∈ Finset.range k, (A i - A (i+1)) :=
        Fin.sum_univ_eq_sum_range (fun i => A i - A (i+1)) k
      _ = _ := Finset.sum_range_sub' A k
  rw [h]
  have h0 : A 0 = lifted D k 0 F q := by
    ext a b
    simp [A, readTensor, ancestorLabel_zero]
  have hk : A k = readTensor (ancestorLabel g k) (F q) := by
    dsimp only [A]
    rw [lifted_diag]
  rw [h0, hk]
  abel

end
end SigmaModel.CostLiftTwo
