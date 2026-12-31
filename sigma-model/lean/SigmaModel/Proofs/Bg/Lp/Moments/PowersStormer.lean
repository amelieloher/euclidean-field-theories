module

public import SigmaModel.Statements.Bg.Lp.PowersStormer
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Powers–Størmer estimate

`PowersStormer.proof` implements the two-eigenbasis argument at L8226–L8229.
-/

public section

open Matrix BigOperators

namespace SigmaModel.Bg

variable {ι : Type*} [Fintype ι]

private theorem sum_sq_eq_trace (M : Matrix ι ι ℝ) :
    (∑ i, ∑ j, M i j ^ 2) = (M * star M).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.star_eq_conjTranspose, pow_two]

variable [DecidableEq ι]

private theorem sum_sq_unitary_mul (P Q : unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    (∑ i, ∑ j, (star (P : Matrix ι ι ℝ) * M * Q) i j ^ 2) = ∑ i, ∑ j, M i j ^ 2 := by
  rw [sum_sq_eq_trace, sum_sq_eq_trace, star_mul, star_mul, star_star]
  have hQ : (Q : Matrix ι ι ℝ) * star (Q : Matrix ι ι ℝ) = 1 := by
    rw [← Unitary.coe_star, Unitary.coe_mul_star_self]
  rw [← mul_assoc, mul_assoc (star (P : Matrix ι ι ℝ) * M), hQ, mul_one]
  rw [mul_assoc (star (P : Matrix ι ι ℝ)), trace_mul_comm (star (P : Matrix ι ι ℝ))]
  simp only [mul_assoc, ← Unitary.coe_star (U := P), Unitary.coe_mul_star_self, mul_one]

private theorem mixed_entries (P Q : unitaryGroup ι ℝ) (a b : ι → ℝ) (i j : ι) :
    (star (P : Matrix ι ι ℝ) *
        (Unitary.conjStarAlgAut ℝ _ P (diagonal a) -
          Unitary.conjStarAlgAut ℝ _ Q (diagonal b)) * Q) i j =
      (a i - b j) * (star (P : Matrix ι ι ℝ) * Q) i j := by
  have hQ : star (Q : Matrix ι ι ℝ) * Q = 1 := Unitary.coe_star_mul_self Q
  simp only [Unitary.conjStarAlgAut_apply, mul_sub, sub_mul, Matrix.sub_apply]
  rw [← mul_assoc (star (P : Matrix ι ι ℝ)), ← mul_assoc (star (P : Matrix ι ι ℝ)),
    Unitary.coe_star_mul_self, one_mul, mul_assoc (diagonal a),
    mul_assoc (star (P : Matrix ι ι ℝ)) (_ * _ * _) (Q : Matrix ι ι ℝ),
    mul_assoc ((Q : Matrix ι ι ℝ) * diagonal b), hQ, mul_one,
    ← mul_assoc (star (P : Matrix ι ι ℝ)), diagonal_mul, mul_diagonal]
  ring

private theorem sq_sub_le_abs_sq_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := by
  have h : |a - b| ≤ a + b := by
    rw [abs_le]
    constructor <;> linarith
  calc
    (a - b) ^ 2 = |a - b| * |a - b| := by rw [← pow_two, sq_abs]
    _ ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |a ^ 2 - b ^ 2| := by rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul]; ring_nf

omit [DecidableEq ι] in
private theorem sum_abs_mul_le (C N : Matrix ι ι ℝ) :
    (∑ i, ∑ j, |C i j| * |N i j|) ≤
      Real.sqrt (∑ i, ∑ j, C i j ^ 2) * Real.sqrt (∑ i, ∑ j, N i j ^ 2) := by
  simpa only [Fintype.sum_prod_type, sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι))
      (fun ij => |C ij.1 ij.2|) (fun ij => |N ij.1 ij.2|)

private theorem sq_sub_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    ((a - b) * c) ^ 2 ≤ |c| * |(a ^ 2 - b ^ 2) * c| := by
  calc
    ((a - b) * c) ^ 2 = (a - b) ^ 2 * c ^ 2 := mul_pow _ _ _
    _ ≤ |a ^ 2 - b ^ 2| * c ^ 2 :=
      mul_le_mul_of_nonneg_right (sq_sub_le_abs_sq_sub ha hb) (sq_nonneg _)
    _ = |c| * |(a ^ 2 - b ^ 2) * c| := by rw [abs_mul, ← sq_abs c]; ring

private theorem conj_diag_sq (P : unitaryGroup ι ℝ) (a : ι → ℝ) :
    Unitary.conjStarAlgAut ℝ _ P (diagonal a) *
        Unitary.conjStarAlgAut ℝ _ P (diagonal a) =
      Unitary.conjStarAlgAut ℝ _ P (diagonal fun i => a i ^ 2) := by
  rw [← map_mul, diagonal_mul_diagonal]
  simp only [pow_two]

private theorem sum_sq_change_of_basis (P Q : unitaryGroup ι ℝ) :
    (∑ i, ∑ j, (star (P : Matrix ι ι ℝ) * Q) i j ^ 2) = Fintype.card ι := by
  have h := sum_sq_unitary_mul P Q (1 : Matrix ι ι ℝ)
  rw [mul_one, sum_sq_eq_trace (1 : Matrix ι ι ℝ), one_mul, star_one, Matrix.trace_one] at h
  exact h

private theorem frobenius_sq_difference (P Q : unitaryGroup ι ℝ) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let A := Unitary.conjStarAlgAut ℝ _ P (diagonal a)
    let B := Unitary.conjStarAlgAut ℝ _ Q (diagonal b)
    (∑ i, ∑ j, (A - B) i j ^ 2) ≤
      Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, (A * A - B * B) i j ^ 2) := by
  intro A B
  let C : Matrix ι ι ℝ := star (P : Matrix ι ι ℝ) * Q
  let M : Matrix ι ι ℝ := star (P : Matrix ι ι ℝ) * (A - B) * Q
  let N : Matrix ι ι ℝ := star (P : Matrix ι ι ℝ) * (A * A - B * B) * Q
  have hM (i j : ι) : M i j = (a i - b j) * C i j := mixed_entries P Q a b i j
  have hN (i j : ι) : N i j = (a i ^ 2 - b j ^ 2) * C i j := by
    simp only [N, A, B, conj_diag_sq]
    exact mixed_entries P Q (fun i => a i ^ 2) (fun j => b j ^ 2) i j
  calc
    _ = ∑ i, ∑ j, M i j ^ 2 := (sum_sq_unitary_mul P Q (A - B)).symm
    _ ≤ ∑ i, ∑ j, |C i j| * |N i j| := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [hM, hN]
      exact sq_sub_mul_le (ha i) (hb j) _
    _ ≤ Real.sqrt (∑ i, ∑ j, C i j ^ 2) * Real.sqrt (∑ i, ∑ j, N i j ^ 2) :=
      sum_abs_mul_le C N
    _ = _ := by rw [sum_sq_change_of_basis P Q, sum_sq_unitary_mul P Q (A * A - B * B)]

private theorem real_spectral_theorem {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    A = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal h.eigenvalues) := by
  simpa [Function.comp_def] using h.spectral_theorem

theorem PowersStormer.proof : PowersStormer.Stmt := by
  intro ι _ _ A B U V hA hB hU hV
  subst U V
  change (∑ i, ∑ j, (A - B) i j ^ 2) ≤
    Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, (A * A - B * B) i j ^ 2)
  rw [real_spectral_theorem hA.isHermitian, real_spectral_theorem hB.isHermitian]
  exact frobenius_sq_difference hA.isHermitian.eigenvectorUnitary hB.isHermitian.eigenvectorUnitary
    _ _ hA.eigenvalues_nonneg hB.eigenvalues_nonneg

end SigmaModel.Bg
