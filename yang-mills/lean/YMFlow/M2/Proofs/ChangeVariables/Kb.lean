module

public import YMFlow.M2.Proofs.ChangeVariables.Blocks
public import YMFlow.Lib.Misc.Misc24

/-!
# l.changevariables: the algebra of `t`-kernels with kernel bounds

`KBK X`: the `t`-kernel `X` has the kernel bound (library `KBt`), so that its products are absolutely
convergent and associative (11:106). Instances for sums, multiples, products, blocks and constants; the
algebra lemmas of the library with these instances.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow YMFlow.Lib.Misc

variable {ι ι' ι'' κ κ' : Type}

/-- The `t`-kernel has the kernel bound (its coefficients are kernels, 11:104). -/
class KBK (X : TKernel ι ι') : Prop where
  kbt : KBt X.toC

theorem KBK.of_isCov [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {X : TKernel ι ι'}
    (h : M2.IsCov adE adE' X) : KBK X := ⟨isCov_kbt h⟩

instance kbk_add (A B : TKernel ι ι') [KBK A] [KBK B] : KBK (A + B) :=
  ⟨by rw [toC_add]; exact KBt_add KBK.kbt KBK.kbt⟩

instance kbk_sub (A B : TKernel ι ι') [KBK A] [KBK B] : KBK (A - B) :=
  ⟨by rw [toC_sub]; exact KBt_sub KBK.kbt KBK.kbt⟩

instance kbk_smul (r : ℝ) (A : TKernel ι ι') [KBK A] : KBK (r • A) :=
  ⟨by rw [toC_smul]; exact KBt_smul _ KBK.kbt⟩

instance kbk_neg (A : TKernel ι ι') [KBK A] : KBK (-A) := by
  have : -A = (-1 : ℝ) • A := by simp
  rw [this]; infer_instance

instance kbk_mul [Fintype ι'] (A : TKernel ι ι') (B : TKernel ι' ι'') [KBK A] [KBK B] : KBK (A.mul B) :=
  ⟨by rw [toC_mul KBK.kbt KBK.kbt]; exact KBt_cmul KBK.kbt KBK.kbt⟩

instance kbk_cst [Fintype ι] [Fintype ι'] (M : Matrix ι ι' ℝ) : KBK (cst M) := ⟨cst_kbt M⟩

instance kbk_one [Fintype ι] [DecidableEq ι] : KBK (TKernel.one : TKernel ι ι) := by
  rw [← cst_one]; infer_instance

instance kbk_zero [Fintype ι] [Fintype ι'] : KBK (0 : TKernel ι ι') := by
  rw [← cst_zero]; infer_instance

instance kbk_fromRows [Fintype ι] [Fintype ι'] (A : TKernel ι κ)
    (B : TKernel ι' κ) [KBK A] [KBK B] : KBK (TKernel.fromRows A B) := by
  classical
  rw [fromRows_eq]; infer_instance

instance kbk_fromCols [Fintype κ] [Fintype κ'] (A : TKernel ι κ)
    (B : TKernel ι κ') [KBK A] [KBK B] : KBK (TKernel.fromCols A B) := by
  classical
  rw [fromCols_eq]; infer_instance

/-! ## The algebra -/

theorem mul_assoc' [Fintype ι'] [Fintype ι''] (A : TKernel ι ι') (B : TKernel ι' ι'') (C : TKernel ι'' κ)
    [KBK A] [KBK B] [KBK C] : (A.mul B).mul C = A.mul (B.mul C) :=
  rmul_assoc KBK.kbt KBK.kbt KBK.kbt

theorem mul_add' [Fintype ι'] (A : TKernel ι ι') (B C : TKernel ι' ι'') [KBK A] [KBK B] [KBK C] :
    A.mul (B + C) = A.mul B + A.mul C := rmul_add KBK.kbt KBK.kbt KBK.kbt

theorem add_mul' [Fintype ι'] (A B : TKernel ι ι') (C : TKernel ι' ι'') [KBK A] [KBK B] [KBK C] :
    (A + B).mul C = A.mul C + B.mul C := radd_mul KBK.kbt KBK.kbt KBK.kbt

theorem mul_sub' [Fintype ι'] (A : TKernel ι ι') (B C : TKernel ι' ι'') [KBK A] [KBK B] [KBK C] :
    A.mul (B - C) = A.mul B - A.mul C := rmul_sub KBK.kbt KBK.kbt KBK.kbt

theorem sub_mul' [Fintype ι'] (A B : TKernel ι ι') (C : TKernel ι' ι'') [KBK A] [KBK B] [KBK C] :
    (A - B).mul C = A.mul C - B.mul C := rsub_mul KBK.kbt KBK.kbt KBK.kbt

theorem mul_smul' [Fintype ι'] (r : ℝ) (A : TKernel ι ι') (B : TKernel ι' ι'') [KBK A] [KBK B] :
    A.mul (r • B) = r • A.mul B := rmul_smul r KBK.kbt KBK.kbt

theorem smul_mul' [Fintype ι'] (r : ℝ) (A : TKernel ι ι') (B : TKernel ι' ι'') [KBK A] [KBK B] :
    (r • A).mul B = r • A.mul B := rsmul_mul r KBK.kbt KBK.kbt

theorem mul_neg' [Fintype ι'] (A : TKernel ι ι') (B : TKernel ι' ι'') [KBK A] [KBK B] :
    A.mul (-B) = -A.mul B := by
  rw [show -B = (-1 : ℝ) • B by simp, mul_smul']; simp

theorem neg_mul' [Fintype ι'] (A : TKernel ι ι') (B : TKernel ι' ι'') [KBK A] [KBK B] :
    (-A).mul B = -A.mul B := by
  rw [show -A = (-1 : ℝ) • A by simp, smul_mul']; simp

theorem mul_one' [Fintype ι'] [DecidableEq ι'] (A : TKernel ι ι') [KBK A] : A.mul TKernel.one = A :=
  rmul_one KBK.kbt

theorem one_mul' [Fintype ι] [DecidableEq ι] (A : TKernel ι ι') [KBK A] : TKernel.one.mul A = A :=
  rone_mul KBK.kbt

theorem fromRows_mul' [Fintype κ] (A : TKernel ι κ) (B : TKernel ι' κ) (X : TKernel κ ι'') [KBK A] [KBK B]
    [KBK X] : (TKernel.fromRows A B).mul X = TKernel.fromRows (A.mul X) (B.mul X) :=
  fromRows_mul KBK.kbt KBK.kbt KBK.kbt

theorem mul_fromCols' [Fintype ι'] (X : TKernel ι ι') (A : TKernel ι' κ) (B : TKernel ι' κ') [KBK X] [KBK A]
    [KBK B] : X.mul (TKernel.fromCols A B) = TKernel.fromCols (X.mul A) (X.mul B) :=
  mul_fromCols KBK.kbt KBK.kbt KBK.kbt

theorem fromCols_mul_fromRows' [Fintype κ] [Fintype κ'] (A : TKernel ι κ) (B : TKernel ι κ')
    (C : TKernel κ ι'') (D : TKernel κ' ι'') [KBK A] [KBK B] [KBK C] [KBK D] :
    (TKernel.fromCols A B).mul (TKernel.fromRows C D) = A.mul C + B.mul D :=
  fromCols_mul_fromRows KBK.kbt KBK.kbt KBK.kbt KBK.kbt

end YMFlow.M2.Proofs.ChangeVariables
