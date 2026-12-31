module
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.M2.Statements.OneLoop
import YMFlow.Lib.Taylor.Taylor05

/-!
# x.covops, helper: `I`, `I*`, the injection of internal functions, `φ ↦ φ̄`, `ψ ↦ ψ(b·)` and `B ↦ χ_B` have
constant symbols (11:171, 11:308)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.CovOps

open YMFlow M2

variable {N : ℕ}

/-- If `A M = M B` with `A`, `B` antisymmetric, then `B Mᵀ = Mᵀ A`. -/
theorem intertwine_transpose {ι ι' : Type} [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℝ} {B : Matrix ι' ι' ℝ}
    {M : Matrix ι ι' ℝ} (hA : A.transpose = -A) (hB : B.transpose = -B) (h : A * M = M * B) :
    B * M.transpose = M.transpose * A := by
  have := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hA, hB] at this
  simpa [Matrix.mul_neg, Matrix.neg_mul] using this.symm

theorem tk_const {ι ι' : Type} (O : TKernel ι ι') (M : Matrix ι ι' ℝ)
    (h1 : ∀ y a a', O 0 y y a a' = M a a')
    (h2 : ∀ n y y' a a', ¬ (n = 0 ∧ y = y') → O n y y' a a' = 0) (n : Fin 3) (y y' : Pt ℤ) :
    O n y y' = if n = 0 ∧ y = y' then M else 0 := by
  by_cases h : n = 0 ∧ y = y'
  · rw [if_pos h]; obtain ⟨rfl, rfl⟩ := h; ext a a'; exact h1 y a a'
  · rw [if_neg h]; ext a a'; exact h2 n y y' a a' h

/-- The matrix of `I` on one cell. -/
def mI (b N : ℕ) : Matrix (CellIdx b N) (FreeIdx b N) ℝ := fun a a' => if a = a'.1 then 1 else 0

theorem injI_eq (b : ℕ) (n : Fin 3) (y y' : Pt ℤ) :
    injI b N n y y' = if n = 0 ∧ y = y' then mI b N else 0 :=
  tk_const _ _ (fun y a a' => by simp [injI, mI])
    (fun n y y' a a' h => by simp only [injI]; rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]) n y y'

theorem link_eq_of {b : ℕ} {a c : CellIdx b N} (h : (a.1, a.2.1) = (c.1, c.2.1)) (y : Pt ℤ) :
    a.link y = c.link y := by
  simp only [Prod.mk.injEq] at h
  simp [CellIdx.link, h.1, h.2]

theorem mI_intw (X : Lie N) (b : ℕ) : adCell X b * mI b N = mI b N * adFree X b := by
  ext a a'
  simp only [Matrix.mul_apply, mI, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  by_cases hf : ¬ inTree b (a.link 0)
  · rw [Fintype.sum_eq_single ⟨a, hf⟩]
    · simp [adCell, adFree, adIdx]
    · intro c hc
      have : a ≠ c.1 := fun h => hc (Subtype.ext h.symm)
      simp [this]
  · push Not at hf
    have h0 : ∀ c : FreeIdx b N, (if a = c.1 then adFree X b c a' else 0) = 0 := by
      intro c
      split_ifs with h
      · exact absurd (h ▸ hf) c.2
      · rfl
    rw [Finset.sum_eq_zero fun c _ => by simpa [ite_mul] using h0 c]
    simp only [adCell, adIdx]
    split_ifs with h
    · exact absurd ((link_eq_of h 0) ▸ hf) a'.2
    · rfl

theorem constCov_injI (X : Lie N) (b : ℕ) : ConstCov (adCell X b) (adFree X b) (injI b N) :=
  Lib.Taylor.constCov_of (mI b N) (mI_intw X b) (injI_eq b)

theorem constCov_injIstar (X : Lie N) (b : ℕ) : ConstCov (adFree X b) (adCell X b) (injIstar b N) := by
  refine Lib.Taylor.constCov_of (mI b N).transpose
    (intertwine_transpose (Lib.Taylor.adCell_transpose X b) (Lib.Taylor.adFree_transpose X b) (mI_intw X b)) fun n y y' => ?_
  simp only [injIstar, TKernel.adj, injI_eq]
  by_cases h : n = 0 ∧ y = y'
  · rw [if_pos ⟨h.1, h.2.symm⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩), if_neg h, Matrix.transpose_zero]

/-- The matrix of the injection of internal functions. -/
def mInt (b N : ℕ) : Matrix (FunIdx b N) (IntIdx b N) ℝ := fun a a' => if a = a'.1 then 1 else 0

theorem mInt_intw (X : Lie N) (b : ℕ) : adFun X b * mInt b N = mInt b N * adInt X b := by
  ext a a'
  simp only [Matrix.mul_apply, mInt, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  by_cases hf : ∃ i, (a.1 i : ℕ) ≠ 0
  · rw [Fintype.sum_eq_single ⟨a, hf⟩]
    · simp [adFun, adInt, adIdx]
    · intro c hc
      have : a ≠ c.1 := fun h => hc (Subtype.ext h.symm)
      simp [this]
  · rw [Finset.sum_eq_zero fun c _ => ?_]
    · simp only [adFun, adIdx]
      split_ifs with h
      · exact absurd (h ▸ a'.2) hf
      · rfl
    · split_ifs with h
      · exact absurd (h ▸ c.2) hf
      · simp

theorem constCov_injInt (X : Lie N) (b : ℕ) : ConstCov (adFun X b) (adInt X b) (injInt b N) := by
  exact Lib.Taylor.constCov_of (mInt b N) (mInt_intw X b) (tk_const _ _ (fun y a a' => by simp [injInt, mInt])
    (fun n y y' a a' h => by simp only [injInt]; rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]))

/-- The matrix of `φ ↦ φ̄`. -/
def mBar (b N : ℕ) : Matrix (FunIdx b N) (FunIdx 1 N) ℝ := fun a a' => if a.2 = a'.2 then 1 else 0

theorem mBar_intw (X : Lie N) (b : ℕ) : adFun X b * mBar b N = mBar b N * adFun X 1 := by
  ext a a'
  simp only [Matrix.mul_apply, mBar, adFun, adIdx, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Fintype.sum_eq_single (a.1, a'.2), Fintype.sum_eq_single (a'.1, a.2)]
  · simp
  · intro c hc
    have : ¬ (a.2 = c.2 ∧ c.1 = a'.1) := by
      rintro ⟨h1, h2⟩; exact hc (Prod.ext h2 h1.symm)
    by_cases h1 : a.2 = c.2
    · simp [show c.1 ≠ a'.1 from fun h2 => this ⟨h1, h2⟩]
    · simp [h1]
  · intro c hc
    have : ¬ (a.1 = c.1 ∧ c.2 = a'.2) := by
      rintro ⟨h1, h2⟩; exact hc (Prod.ext h1.symm h2)
    by_cases h1 : a.1 = c.1
    · simp [show c.2 ≠ a'.2 from fun h2 => this ⟨h1, h2⟩]
    · simp [h1]

theorem constCov_barExt (X : Lie N) (b : ℕ) : ConstCov (adFun X b) (adFun X 1) (barExt b N) := by
  exact Lib.Taylor.constCov_of (mBar b N) (mBar_intw X b) (tk_const _ _ (fun y a a' => by simp [barExt, mBar])
    (fun n y y' a a' h => by simp only [barExt]; rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]))

/-- The matrix of `ψ ↦ ψ(b·)`. -/
def mRes (b N : ℕ) : Matrix (FunIdx 1 N) (FunIdx b N) ℝ := fun a a' =>
  if (∀ i, (a'.1 i : ℕ) = 0) ∧ a.2 = a'.2 then 1 else 0

theorem mRes_intw (X : Lie N) (b : ℕ) (hb : 0 < b) :
    adFun X 1 * mRes b N = mRes b N * adFun X b := by
  ext a a'
  let z0 : Dir → Fin b := fun _ => ⟨0, hb⟩
  simp only [Matrix.mul_apply, mRes, adFun, adIdx, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Fintype.sum_eq_single (a.1, a'.2), Fintype.sum_eq_single (z0, a.2)]
  · by_cases h0 : ∀ i, (a'.1 i : ℕ) = 0
    · have : z0 = a'.1 := by funext i; exact Fin.ext (h0 i).symm
      simp [h0, this]
    · have : z0 ≠ a'.1 := fun h => h0 fun i => by rw [← h]
      simp [h0, this]
  · intro c hc
    by_cases h1 : (∀ i, (c.1 i : ℕ) = 0) ∧ a.2 = c.2
    · exact absurd (Prod.ext (funext fun i => Fin.ext (h1.1 i)) h1.2.symm) hc
    · simp [h1]
  · intro c hc
    by_cases h1 : a.1 = c.1
    · have : c.2 ≠ a'.2 := fun h2 => hc (Prod.ext h1.symm h2)
      simp [this]
    · simp [h1]

theorem constCov_restrB (X : Lie N) (b : ℕ) (hb : 0 < b) :
    ConstCov (adFun X 1) (adFun X b) (restrB b N) := by
  exact Lib.Taylor.constCov_of (mRes b N) (mRes_intw X b hb) (tk_const _ _ (fun y a a' => by simp [restrB, mRes])
    (fun n y y' a a' h => by simp only [restrB]; rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]))

/-- The matrix of `B ↦ χ_B`. -/
def mChi (b N : ℕ) : Matrix (IntIdx b N) (CellIdx 1 N) ℝ := fun a a' =>
  if a.1.2 = a'.2.2 then ((a.1.1 a'.2.1 : ℕ) : ℝ) / b else 0

theorem mChi_intw (X : Lie N) (b : ℕ) : adInt X b * mChi b N = mChi b N * adCell X 1 := by
  ext a a'
  simp only [Matrix.mul_apply, mChi, adInt, adCell, adIdx, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Fintype.sum_eq_single ⟨(a.1.1, a'.2.2), a.2⟩, Fintype.sum_eq_single (a'.1, a'.2.1, a.1.2)]
  · simp only [if_true]
    ring
  · intro c hc
    by_cases h1 : a.1.2 = c.2.2
    · by_cases h2 : (c.1, c.2.1) = (a'.1, a'.2.1)
      · simp only [Prod.mk.injEq] at h2
        exact absurd (show c = (a'.1, a'.2.1, a.1.2) from Prod.ext h2.1 (Prod.ext h2.2 h1.symm)) hc
      · simp [h2]
    · simp [h1]
  · intro c hc
    by_cases h1 : a.1.1 = c.1.1
    · have : c.1.2 ≠ a'.2.2 := fun h2 => hc (Subtype.ext (Prod.ext h1.symm h2))
      simp [this]
    · simp [h1]

theorem constCov_chiMap (X : Lie N) (b : ℕ) : ConstCov (adInt X b) (adCell X 1) (chiMap b N) := by
  exact Lib.Taylor.constCov_of (mChi b N) (mChi_intw X b) (tk_const _ _ (fun y a a' => by simp [chiMap, mChi])
    (fun n y y' a a' h => by simp only [chiMap]; rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]))

end YMFlow.M2.Proofs.CovOps
