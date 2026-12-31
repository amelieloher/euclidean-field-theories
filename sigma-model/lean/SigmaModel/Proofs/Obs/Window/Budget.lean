module

public import SigmaModel.Proofs.Obs.Window.Finite

/-!
# Weighted finite matrix estimates
Row and column estimates for `WindowBounds` and the absolute walks in `WindowLogDet`,
paper L1184–L1193 and L1199.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix

namespace SigmaModel.ObsWindow

variable {ι : Type*} [Fintype ι]

def RowBudget (d : ι → ι → ℝ) (a : ℝ) (X : Matrix ι ι ℝ) (p : ℝ) : Prop :=
  ∀ i, ∑ j, Real.exp (a * d i j) * |X i j| ≤ p

def MatrixBudget (d : ι → ι → ℝ) (a : ℝ) (X : Matrix ι ι ℝ) (p : ℝ) : Prop :=
  RowBudget d a X p ∧ RowBudget d a Xᵀ p

variable {d : ι → ι → ℝ} {a p q : ℝ} {X Y : Matrix ι ι ℝ}

theorem MatrixBudget.mono (h : MatrixBudget d a X p) (hpq : p ≤ q) :
    MatrixBudget d a X q := ⟨fun i => (h.1 i).trans hpq, fun i => (h.2 i).trans hpq⟩

theorem MatrixBudget.transpose (h : MatrixBudget d a X p) : MatrixBudget d a Xᵀ p :=
  ⟨h.2, by simpa only [transpose_transpose] using h.1⟩

theorem RowBudget.unweighted (h : RowBudget d a X p) (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j)
    (i : ι) : ∑ j, |X i j| ≤ p :=
  (Finset.sum_le_sum (fun j _ => le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg ha (hd i j))))).trans (h i)

theorem RowBudget.mul (hX : RowBudget d a X p) (hY : RowBudget d a Y q) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hd : ∀ i j k, d i k ≤ d i j + d j k) :
    RowBudget d a (X * Y) (p * q) := by
  intro i
  calc
    _ ≤ ∑ k, ∑ j, (Real.exp (a * d i j) * |X i j|) * (Real.exp (a * d j k) * |Y j k|) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Matrix.mul_apply]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, mul_mul_mul_comm, ← Real.exp_add, ← mul_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hd i j k) ha)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = ∑ j, (Real.exp (a * d i j) * |X i j|) * ∑ k, Real.exp (a * d j k) * |Y j k| := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ j, (Real.exp (a * d i j) * |X i j|) * q :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY j) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hX i) hq

theorem MatrixBudget.mul (hX : MatrixBudget d a X p) (hY : MatrixBudget d a Y q)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : ∀ i j k, d i k ≤ d i j + d j k) :
    MatrixBudget d a (X * Y) (p * q) := by
  refine ⟨hX.1.mul hY.1 ha hq hd, ?_⟩
  rw [transpose_mul, mul_comm p q]
  exact hY.2.mul hX.2 ha hp hd

private theorem RowBudget.add (hX : RowBudget d a X p) (hY : RowBudget d a Y q) :
    RowBudget d a (X + Y) (p + q) := by
  intro i
  refine le_trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (abs_add_le (X i j) (Y i j)) (Real.exp_pos _).le) ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (hX i) (hY i)

theorem MatrixBudget.add (hX : MatrixBudget d a X p) (hY : MatrixBudget d a Y q) :
    MatrixBudget d a (X + Y) (p + q) := by
  exact ⟨hX.1.add hY.1, hX.2.add hY.2⟩

private theorem RowBudget.smul (hX : RowBudget d a X p) (s : ℝ) :
    RowBudget d a (s • X) (|s| * p) := by
  intro i
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, mul_left_comm (Real.exp _) |s|,
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hX i) (abs_nonneg _)

theorem MatrixBudget.smul (hX : MatrixBudget d a X p) (s : ℝ) :
    MatrixBudget d a (s • X) (|s| * p) :=
  ⟨hX.1.smul s, hX.2.smul s⟩

theorem MatrixBudget.symmetrize (hX : MatrixBudget d a X p) :
    MatrixBudget d a ((2 : ℝ)⁻¹ • (X + Xᵀ)) p := by
  convert (hX.add hX.transpose).smul (2 : ℝ)⁻¹ using 1
  rw [abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
  ring

theorem matrix_one_budget [DecidableEq ι] (d : ι → ι → ℝ) (a : ℝ)
    (hd : ∀ i, d i i = 0) : MatrixBudget d a (1 : Matrix ι ι ℝ) 1 := by
  have h : RowBudget d a (1 : Matrix ι ι ℝ) 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [hd]
    · intro j _ hji
      simp [hji.symm]
    · simp
  exact ⟨h, by simpa only [transpose_one] using h⟩

theorem abs_quad_le (hX : MatrixBudget d a X p) (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j)
    (f : ι → ℝ) : |f ⬝ᵥ (X *ᵥ f)| ≤ p * ∑ i, f i ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, |X i j| * ((f i ^ 2 + f j ^ 2) / 2) := by
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      simp only [abs_mul]
      calc
        |f i| * (|X i j| * |f j|) = |X i j| * (|f i| * |f j|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          nlinarith [sq_nonneg (|f i| - |f j|), sq_abs (f i), sq_abs (f j)]) (abs_nonneg _)
    _ = (∑ i, f i ^ 2 * ∑ j, |X i j|) / 2 + (∑ j, f j ^ 2 * ∑ i, |X i j|) / 2 := by
      have h : ∑ i, ∑ j, |X i j| * f j ^ 2 = ∑ j, f j ^ 2 * ∑ i, |X i j| := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, mul_comm (abs _)]
      calc
        _ = (∑ i, ∑ j, (|X i j| * f i ^ 2 + |X i j| * f j ^ 2)) / 2 := by
          simp only [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, h, add_div]
          congr 2
          simp only [Finset.mul_sum, mul_comm (abs _)]
    _ ≤ _ := by
      have h₁ : ∑ i, f i ^ 2 * ∑ j, |X i j| ≤ ∑ i, f i ^ 2 * p :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hX.1.unweighted ha hd i)
          (sq_nonneg _)
      have h₂ : ∑ j, f j ^ 2 * ∑ i, |X i j| ≤ ∑ j, f j ^ 2 * p :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hX.2.unweighted ha hd j)
          (sq_nonneg _)
      rw [← Finset.sum_mul] at h₁ h₂
      calc
        _ ≤ ((∑ i, f i ^ 2) * p) / 2 + ((∑ i, f i ^ 2) * p) / 2 :=
          add_le_add (div_le_div_of_nonneg_right h₁ (by norm_num))
            (div_le_div_of_nonneg_right h₂ (by norm_num))
        _ = _ := by rw [← Finset.mul_sum]; ring

end SigmaModel.ObsWindow
