module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential of a real matrix, applied to a vector

For the heat-bath dynamics of a finite Ising model (paper `paper/phi44eps.tex`, lines 9376–9405). The vector `e^A v` is the sum of the series `∑ (n!)⁻¹ Aⁿ v`, so an
inequality or an identity that every power of `A` respects passes to the exponential.
-/

public section

open scoped Matrix Nat

namespace Phi44Eps.Proofs.HeatBath

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem hasSum_exp (A : Matrix m m ℝ) : HasSum (fun k : ℕ => ((k ! : ℝ)⁻¹) • A ^ k) (NormedSpace.exp A) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A

theorem continuous_exp : Continuous (NormedSpace.exp : Matrix m m ℝ → Matrix m m ℝ) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_continuous

theorem hasSum_exp_apply (A : Matrix m m ℝ) (i j : m) : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * (A ^ k) i j) (NormedSpace.exp A i j) :=
  Pi.hasSum.1 (Pi.hasSum.1 (hasSum_exp A) i) j

/-- `e^A v = ∑ (k!)⁻¹ Aᵏ v`, in every coordinate. -/
theorem hasSum_exp_mulVec (A : Matrix m m ℝ) (v : m → ℝ) (i : m) :
    HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * (A ^ k *ᵥ v) i) ((NormedSpace.exp A *ᵥ v) i) := by
  have h := hasSum_sum (s := Finset.univ) fun j _ => (hasSum_exp_apply A i j).mul_right (v j)
  simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using h

theorem pow_succ_mulVec (A : Matrix m m ℝ) (k : ℕ) (v : m → ℝ) : A ^ (k + 1) *ᵥ v = A *ᵥ (A ^ k *ᵥ v) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

/-- If `T` intertwines `B` and `A`, then it intertwines their exponentials. -/
theorem exp_mulVec_intertwine {A : Matrix m m ℝ} {B : Matrix n n ℝ} (T : Matrix m n ℝ) (h : ∀ v, A *ᵥ (T *ᵥ v) = T *ᵥ (B *ᵥ v)) (v : n → ℝ) :
    NormedSpace.exp A *ᵥ (T *ᵥ v) = T *ᵥ (NormedSpace.exp B *ᵥ v) := by
  have hk (k : ℕ) : A ^ k *ᵥ (T *ᵥ v) = T *ᵥ (B ^ k *ᵥ v) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ_mulVec, ih, h, pow_succ_mulVec]
  funext i
  refine (hasSum_exp_mulVec A (T *ᵥ v) i).unique ?_
  have := hasSum_sum (s := Finset.univ) fun j _ => (hasSum_exp_mulVec B v j).mul_left (T i j)
  simp only [hk]
  change HasSum _ (∑ j, T i j * (NormedSpace.exp B *ᵥ v) j)
  convert this using 2 with k
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem pow_apply_nonneg {A : Matrix m m ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : m) : 0 ≤ (A ^ k) i j := by
  induction k generalizing j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih => rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (hA l j)

theorem pow_apply_mono {A B : Matrix m m ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) (i j : m) : (A ^ k) i j ≤ (B ^ k) i j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun l _ => mul_le_mul (ih l) (hAB l j) (hA l j) (pow_apply_nonneg (fun a b => (hA a b).trans (hAB a b)) k i l)

theorem exp_apply_nonneg {A : Matrix m m ℝ} (hA : ∀ i j, 0 ≤ A i j) (i j : m) : 0 ≤ NormedSpace.exp A i j :=
  (hasSum_exp_apply A i j).nonneg fun k => mul_nonneg (by positivity) (pow_apply_nonneg hA k i j)

/-- The exponential is increasing on the matrices with nonnegative entries. -/
theorem exp_apply_mono {A B : Matrix m m ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (i j : m) :
    NormedSpace.exp A i j ≤ NormedSpace.exp B i j :=
  hasSum_le (fun k => mul_le_mul_of_nonneg_left (pow_apply_mono hA hAB k i j) (by positivity)) (hasSum_exp_apply A i j) (hasSum_exp_apply B i j)

/-- If the row `i` of `A` vanishes, then the row `i` of `e^A` is that of the identity. -/
theorem exp_apply_of_row_eq_zero {A : Matrix m m ℝ} {i j : m} (hA : ∀ l, A i l = 0) (hij : i ≠ j) : NormedSpace.exp A i j = 0 := by
  refine (hasSum_exp_apply A i j).unique ?_
  convert hasSum_zero using 2 with k
  cases k with
  | zero => simp [Matrix.one_apply_ne hij]
  | succ k => simp [pow_succ', Matrix.mul_apply, hA]

/-- `e^{A + c} = e^c e^A` for a number `c`. -/
theorem exp_add_smul_one (A : Matrix m m ℝ) (c : ℝ) : NormedSpace.exp (A + c • (1 : Matrix m m ℝ)) = Real.exp c • NormedSpace.exp A := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right c)]
  have : NormedSpace.exp (c • (1 : Matrix m m ℝ)) = Real.exp c • (1 : Matrix m m ℝ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    rw [Pi.exp_def]
    simp [Real.exp_eq_exp_ℝ]
  rw [this, Matrix.mul_smul, mul_one]

theorem hasDerivAt_exp_smul (A : Matrix m m ℝ) (t : ℝ) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t :=
  open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const (𝕂 := ℝ) A t

theorem commute_exp_smul (A : Matrix m m ℝ) (t : ℝ) : NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) :=
  (((Commute.refl A).smul_right t).exp_right).eq.symm

theorem hasDerivAt_exp_smul_apply (A : Matrix m m ℝ) (t : ℝ) (i j : m) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) i j) ((NormedSpace.exp (t • A) * A) i j) t :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_exp_smul A t) i) j

theorem continuous_exp_smul_apply (A : Matrix m m ℝ) (i j : m) : Continuous fun s : ℝ => NormedSpace.exp (s • A) i j :=
  (continuous_exp.comp (continuous_id.smul continuous_const)).matrix_elem i j

end Phi44Eps.Proofs.HeatBath
