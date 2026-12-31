module

public import YMFlow.Lib.Misc.Misc23
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.Misc22
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.SUChart.SUChart04

/-!
# l.changevariables: constant `t`-kernels and blocks of `t`-kernels

`cst M` is the constant `t`-kernel with the matrix `M` at `t⁰` on the diagonal; a product with it needs no
summability. Blocks (`TKernel.fromRows`, `TKernel.fromCols`): products, adjoints, sums, covariance.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc

variable {ι ι' ι'' κ κ' : Type}

/-- The constant `t`-kernel `M`. -/
@[expose] def cst (M : Matrix ι ι' ℝ) : TKernel ι ι' := fun n y y' => if n = 0 ∧ y = y' then M else 0

private theorem cst_comp [Fintype ι'] (M : Matrix ι ι' ℝ) (a : Fin 3) (X : KernelM ι' ι'') (y y'' : Pt ℤ) :
    (cst M a).comp X y y'' = if a = 0 then M * X y y'' else 0 := by
  unfold KernelM.comp cst
  rw [tsum_eq_single y fun u hu => by simp [Ne.symm hu]]
  split_ifs <;> simp_all

private theorem comp_cst [Fintype ι'] (X : KernelM ι ι') (M : Matrix ι' ι'' ℝ) (b : Fin 3) (y y'' : Pt ℤ) :
    X.comp (cst M b) y y'' = if b = 0 then X y y'' * M else 0 := by
  unfold KernelM.comp cst
  rw [tsum_eq_single y'' fun u hu => by simp [hu]]
  split_ifs <;> simp_all

theorem cst_mul [Fintype ι'] (M : Matrix ι ι' ℝ) (X : TKernel ι' ι'') :
    (cst M).mul X = fun n y y' => M * X n y y' := by
  funext n y y''
  simp only [TKernel.mul, cst_comp]
  fin_cases n <;> simp [Fin.sum_univ_three]

theorem mul_cst [Fintype ι'] (X : TKernel ι ι') (M : Matrix ι' ι'' ℝ) :
    X.mul (cst M) = fun n y y' => X n y y' * M := by
  funext n y y''
  simp only [TKernel.mul, comp_cst]
  fin_cases n <;> simp [Fin.sum_univ_three]

theorem cst_mul_cst [Fintype ι'] (M : Matrix ι ι' ℝ) (M' : Matrix ι' ι'' ℝ) :
    (cst M).mul (cst M') = cst (M * M') := by
  rw [cst_mul]
  funext n y y'
  simp only [cst]
  split_ifs <;> simp

theorem cst_one [DecidableEq ι] : cst (1 : Matrix ι ι ℝ) = TKernel.one := rfl

theorem cst_zero : cst (0 : Matrix ι ι' ℝ) = 0 := by
  funext n y y'; simp [cst]

theorem cst_sub (M M' : Matrix ι ι' ℝ) : cst (M - M') = cst M - cst M' := by
  funext n y y'; simp only [cst, Pi.sub_apply]; split_ifs <;> simp

theorem cst_adj (M : Matrix ι ι' ℝ) : (cst M).adj = cst M.transpose := by
  funext n y y'
  simp only [TKernel.adj, cst, eq_comm (a := y')]
  split_ifs <;> simp

theorem cst_isCov [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {M : Matrix ι ι' ℝ} (h : adE * M = M * adE') : M2.IsCov adE adE' (cst M) :=
  ⟨_, YMFlow.Lib.Taylor.isCovariantWith_const M h fun _ _ _ => rfl⟩

theorem cst_cov [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {M : Matrix ι ι' ℝ} (h : adE * M = M * adE') :
    (cst M).IsCovariantWith adE adE' (fun z n => if z = 0 ∧ n = 0 then M else 0) :=
  YMFlow.Lib.Taylor.isCovariantWith_const M h fun _ _ _ => rfl

theorem cst_kbt [Fintype ι] [Fintype ι'] (M : Matrix ι ι' ℝ) : KBt (cst M).toC :=
  isCov_kbt (cst_isCov (adE := 0) (adE' := 0) (by simp))

/-! ## Blocks -/

private theorem hasSum_fromRows {α : Type} {f : α → Matrix ι κ ℝ} {g : α → Matrix ι' κ ℝ}
    {a : Matrix ι κ ℝ} {b : Matrix ι' κ ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun u => Matrix.fromRows (f u) (g u)) (Matrix.fromRows a b) := by
  refine Pi.hasSum.2 fun i => ?_
  rcases i with i | i
  · exact Pi.hasSum.1 hf i
  · exact Pi.hasSum.1 hg i

private theorem hasSum_fromCols {α : Type} {f : α → Matrix ι κ ℝ} {g : α → Matrix ι κ' ℝ}
    {a : Matrix ι κ ℝ} {b : Matrix ι κ' ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun u => Matrix.fromCols (f u) (g u)) (Matrix.fromCols a b) := by
  refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
  rcases j with j | j
  · exact Pi.hasSum.1 (Pi.hasSum.1 hf i) j
  · exact Pi.hasSum.1 (Pi.hasSum.1 hg i) j

private theorem comp_fromRows [Fintype κ] {A : TKernel ι κ} {B : TKernel ι' κ} {X : TKernel κ ι''}
    (hA : KBt A.toC) (hB : KBt B.toC) (hX : KBt X.toC) (a b : Fin 3) (y y'' : Pt ℤ) :
    (TKernel.fromRows A B a).comp (X b) y y'' =
      Matrix.fromRows ((A a).comp (X b) y y'') ((B a).comp (X b) y y'') := by
  unfold KernelM.comp TKernel.fromRows
  simp only [Matrix.fromRows_mul]
  exact (hasSum_fromRows (summable_real (hA a) (hX b) y y'').hasSum
    (summable_real (hB a) (hX b) y y'').hasSum).tsum_eq

private theorem comp_fromCols [Fintype ι'] {X : TKernel ι ι'} {A : TKernel ι' κ} {B : TKernel ι' κ'}
    (hX : KBt X.toC) (hA : KBt A.toC) (hB : KBt B.toC) (a b : Fin 3) (y y'' : Pt ℤ) :
    (X a).comp (TKernel.fromCols A B b) y y'' =
      Matrix.fromCols ((X a).comp (A b) y y'') ((X a).comp (B b) y y'') := by
  unfold KernelM.comp TKernel.fromCols
  simp only [Matrix.mul_fromCols]
  exact (hasSum_fromCols (summable_real (hX a) (hA b) y y'').hasSum
    (summable_real (hX a) (hB b) y y'').hasSum).tsum_eq

private theorem comp_fromCols_fromRows [Fintype κ] [Fintype κ'] {A : TKernel ι κ} {B : TKernel ι κ'}
    {C : TKernel κ ι''} {D : TKernel κ' ι''} (hA : KBt A.toC) (hB : KBt B.toC) (hC : KBt C.toC)
    (hD : KBt D.toC) (a b : Fin 3) (y y'' : Pt ℤ) :
    (TKernel.fromCols A B a).comp (TKernel.fromRows C D b) y y'' =
      (A a).comp (C b) y y'' + (B a).comp (D b) y y'' := by
  unfold KernelM.comp TKernel.fromCols TKernel.fromRows
  simp only [Matrix.fromCols_mul_fromRows]
  exact ((summable_real (hA a) (hC b) y y'').hasSum.add (summable_real (hB a) (hD b) y y'').hasSum).tsum_eq

theorem fromRows_mul [Fintype κ] {A : TKernel ι κ} {B : TKernel ι' κ} {X : TKernel κ ι''}
    (hA : KBt A.toC) (hB : KBt B.toC) (hX : KBt X.toC) :
    (TKernel.fromRows A B).mul X = TKernel.fromRows (A.mul X) (B.mul X) := by
  funext n y y''
  simp only [TKernel.mul, comp_fromRows hA hB hX]
  ext (i | i) j <;>
    simp only [TKernel.fromRows, TKernel.mul, Matrix.sum_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr] <;>
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_ <;> split_ifs <;> simp

theorem mul_fromCols [Fintype ι'] {X : TKernel ι ι'} {A : TKernel ι' κ} {B : TKernel ι' κ'}
    (hX : KBt X.toC) (hA : KBt A.toC) (hB : KBt B.toC) :
    X.mul (TKernel.fromCols A B) = TKernel.fromCols (X.mul A) (X.mul B) := by
  funext n y y''
  simp only [TKernel.mul, comp_fromCols hX hA hB]
  ext i (j | j) <;>
    simp only [TKernel.fromCols, TKernel.mul, Matrix.sum_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr] <;>
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_ <;> split_ifs <;> simp

theorem fromCols_mul_fromRows [Fintype κ] [Fintype κ'] {A : TKernel ι κ} {B : TKernel ι κ'}
    {C : TKernel κ ι''} {D : TKernel κ' ι''} (hA : KBt A.toC) (hB : KBt B.toC) (hC : KBt C.toC)
    (hD : KBt D.toC) :
    (TKernel.fromCols A B).mul (TKernel.fromRows C D) = A.mul C + B.mul D := by
  funext n y y''
  simp only [TKernel.mul, comp_fromCols_fromRows hA hB hC hD, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-! ## Pure identities of blocks -/

theorem adj_fromRows (A : TKernel ι κ) (B : TKernel ι' κ) :
    (TKernel.fromRows A B).adj = TKernel.fromCols A.adj B.adj := by
  funext n y y'; simp [TKernel.adj, TKernel.fromRows, TKernel.fromCols, Matrix.transpose_fromRows]

theorem adj_fromCols (A : TKernel ι κ) (B : TKernel ι κ') :
    (TKernel.fromCols A B).adj = TKernel.fromRows A.adj B.adj := by
  funext n y y'; simp [TKernel.adj, TKernel.fromRows, TKernel.fromCols, Matrix.transpose_fromCols]

theorem fromRows_add (A A' : TKernel ι κ) (B B' : TKernel ι' κ) :
    TKernel.fromRows (A + A') (B + B') = TKernel.fromRows A B + TKernel.fromRows A' B' := by
  funext n y y'; ext (i | i) j <;> simp [TKernel.fromRows]

theorem fromCols_add (A A' : TKernel ι κ) (B B' : TKernel ι κ') :
    TKernel.fromCols (A + A') (B + B') = TKernel.fromCols A B + TKernel.fromCols A' B' := by
  funext n y y'; ext i (j | j) <;> simp [TKernel.fromCols]

theorem fromCols_sub (A A' : TKernel ι κ) (B B' : TKernel ι κ') :
    TKernel.fromCols (A - A') (B - B') = TKernel.fromCols A B - TKernel.fromCols A' B' := by
  funext n y y'; ext i (j | j) <;> simp [TKernel.fromCols]

theorem fromCols_smul (r : ℝ) (A : TKernel ι κ) (B : TKernel ι κ') :
    TKernel.fromCols (r • A) (r • B) = r • TKernel.fromCols A B := by
  funext n y y'; ext i (j | j) <;> simp [TKernel.fromCols]

theorem fromRows_zero : TKernel.fromRows (0 : TKernel ι κ) (0 : TKernel ι' κ) = 0 := by
  funext n y y'; ext (i | i) j <;> simp [TKernel.fromRows]

theorem tkSum_eq (A : TKernel ι κ) (B : TKernel ι' κ') :
    M2.tkSum A B = TKernel.fromRows (TKernel.fromCols A 0) (TKernel.fromCols 0 B) := by
  funext n y y'; ext (i | i) (j | j) <;> simp [M2.tkSum, TKernel.fromRows, TKernel.fromCols]

/-! ## Covariance of blocks -/

theorem fromCols_eq [Fintype ι'] [Fintype ι''] [DecidableEq ι'] [DecidableEq ι''] (A : TKernel ι ι') (B : TKernel ι ι'') :
    TKernel.fromCols A B = A.mul (cst (Matrix.fromCols 1 0)) + B.mul (cst (Matrix.fromCols 0 1)) := by
  rw [mul_cst, mul_cst]
  funext n y y'
  ext i (j | j) <;> simp [TKernel.fromCols, Matrix.mul_fromCols]

theorem fromRows_eq [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (A : TKernel ι κ) (B : TKernel ι' κ) :
    TKernel.fromRows A B = (cst (Matrix.fromRows 1 0)).mul A + (cst (Matrix.fromRows 0 1)).mul B := by
  rw [cst_mul, cst_mul]
  funext n y y'
  ext (i | i) j <;> simp [TKernel.fromRows, Matrix.fromRows_mul]

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem isCov_fromCols [DecidableEq κ] [DecidableEq κ'] {adE : Matrix ι ι ℝ} {adA : Matrix κ κ ℝ} {adB : Matrix κ' κ' ℝ}
    {A : TKernel ι κ} {B : TKernel ι κ'} (hA : M2.IsCov adE adA A) (hB : M2.IsCov adE adB B) :
    M2.IsCov adE (M2.adSum adA adB) (TKernel.fromCols A B) := by
  rw [fromCols_eq]
  refine isCov_add (isCov_mul hA (cst_isCov ?_)) (isCov_mul hB (cst_isCov ?_)) <;>
    simp [M2.adSum, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]

theorem isCov_fromRows [DecidableEq ι] [DecidableEq ι'] {adA : Matrix ι ι ℝ} {adB : Matrix ι' ι' ℝ} {adE : Matrix κ κ ℝ}
    {A : TKernel ι κ} {B : TKernel ι' κ} (hA : M2.IsCov adA adE A) (hB : M2.IsCov adB adE B) :
    M2.IsCov (M2.adSum adA adB) adE (TKernel.fromRows A B) := by
  rw [fromRows_eq]
  refine isCov_add (isCov_mul (cst_isCov ?_) hA) (isCov_mul (cst_isCov ?_) hB) <;>
    simp [M2.adSum, Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows]

theorem isCov_zero {adE : Matrix ι ι ℝ} {adE' : Matrix κ κ ℝ} : M2.IsCov adE adE' (0 : TKernel ι κ) := by
  rw [← cst_zero]; exact cst_isCov (by simp)

end YMFlow.M2.Proofs.ChangeVariables
