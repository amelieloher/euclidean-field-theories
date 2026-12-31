module

public import SigmaModel.Statements.Cost.Path
public import SigmaModel.Proofs.FormCalc.Labels.LabelBasis

/-!
# Rotation path algebra (L5041, L5055–L5059, L5074–L5084)

Algebraic identities for the retained and discarded matrices along a path.
-/

public section

open scoped Matrix

namespace SigmaModel.CostPathLength

open FormCalc

/-- The squared rotation norm is nonnegative and separates zero. -/
theorem soNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ soNormSq A := by
  simp only [soNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_self_nonneg _) (by norm_num)

theorem soNormSq_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : soNormSq A = 0) : A = 0 := by
  have hs : (∑ i, ∑ j, A j i * A j i) = 0 := by
    simpa only [soNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] using h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A j i))).mp hs
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_self_nonneg (A k j))).mp (hi j (Finset.mem_univ _)) i (Finset.mem_univ _)
  simpa using hj

theorem soNormSq_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    soNormSq (c • A) = c ^ 2 * soNormSq A := by
  simp only [soNormSq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  ring

theorem horizontal_smul {n : ℕ} (e : Amb n) (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    horizontalPart e (c • A) = c • horizontalPart e A := by
  simp [horizontalPart, Matrix.smul_mulVec, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    smul_sub]

theorem plane_skew {n : ℕ} (i j : Fin n) : (planeGen i j).transpose = -planeGen i j := by
  simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

theorem plane_norm {n : ℕ} (i j : Fin n) (h : i < j) : soNormSq (planeGen i j) = 1 := by
  have hne : i ≠ j := ne_of_lt h
  simp [soNormSq, planeGen, Matrix.transpose_sub, Matrix.transpose_single,
    Matrix.sub_mul, Matrix.mul_sub, hne, Ne.symm hne]

/-- Both projections contract the squared rotation norm. -/
theorem projection_contract {n : ℕ} (e : Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) :
    soNormSq (horizontalPart e A) ≤ soNormSq A ∧
    soNormSq (verticalPart e A) ≤ soNormSq A := by
  have h := (PinProjections.proof n e A hA).2.2.2.2.2.2.1
  constructor <;> linarith [soNormSq_nonneg (horizontalPart e A),
    soNormSq_nonneg (verticalPart e A)]

/-- The retained matrix after a list of projections. -/
@[expose] noncomputable def retain {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ks : List ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ks.foldl (fun U k => horizontalPart (s k) U) A

theorem retain_append {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ks ls : List ℕ) :
    retain s A (ks ++ ls) = retain s (retain s A ks) ls := by
  simp [retain, List.foldl_append]

theorem retain_skew {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (ks : List ℕ) :
    (retain s A ks).transpose = -retain s A ks := by
  induction ks generalizing A with
  | nil => exact hA
  | cons k ks ih =>
    exact ih _ (PinProjections.proof n (s k) A hA).1

theorem retain_norm_le {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (ks : List ℕ) :
    soNormSq (retain s A ks) ≤ soNormSq A := by
  induction ks generalizing A with
  | nil => exact le_rfl
  | cons k ks ih =>
    exact (ih _ (PinProjections.proof n (s k) A hA).1).trans
      (projection_contract (s k) A hA).1

theorem retain_last {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ks : List ℕ) (hne : ks ≠ []) :
    (((costPath s A ks).getLast?).map (fun v => v.2.1)).getD 0 = retain s A ks := by
  induction ks generalizing A with
  | nil => exact (hne rfl).elim
  | cons k ks ih =>
    cases ks with
    | nil => rfl
    | cons l ls =>
      simpa only [costPath, List.getLast?_cons_cons, retain, List.foldl_cons] using
        ih (horizontalPart (s k) A) (List.cons_ne_nil _ _)

/-- The entry at index i uses all projections up to that index. -/
theorem path_entry {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ks : List ℕ) (i : ℕ) (hi : i < ks.length) :
    ((costPath s A ks)[i]?).getD (0, 0, 0) =
      (getElem ks i hi, retain s A (ks.take (i + 1)),
        verticalPart (s (getElem ks i hi)) (retain s A (ks.take i))) := by
  induction ks generalizing A i with
  | nil => simp at hi
  | cons k ks ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [costPath, List.getElem?_cons_succ, List.getElem_cons_succ,
        List.take_succ_cons, retain, List.foldl_cons] using
        ih (horizontalPart (s k) A) i (by simpa using hi)

end SigmaModel.CostPathLength

