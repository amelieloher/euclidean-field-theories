module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schur's test for quadratic forms on a countable set

Paper `paper/phi44eps.tex`, e.vol.schur (line 5786): "A symmetric nonnegative matrix is bounded on `ℓ²` by its row sums". `RowsLe K R` says that `K` is symmetric and nonnegative and that its rows have sums of at most `R`.

* `RowsLe.abs_form_le`: `|∑ v(x) K(x,y) v(y)| ≤ R |v|²`, with an absolutely convergent double series.
* `RowsLe.le_form`: if `R = 1` and the diagonal entries are at least `a`, then the form is at least `(2a - 1)|v|²`.
-/

public section

namespace Phi44Eps.Proofs.SpectrumKernel

variable {X : Type*}

/-- `K` is symmetric and nonnegative, and its rows have sums of at most `R`. -/
structure RowsLe (K : X → X → ℝ) (R : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  symm : ∀ x y, K x y = K y x
  summable : ∀ x, Summable (K x)
  tsum_le : ∀ x, ∑' y, K x y ≤ R

variable {K : X → X → ℝ} {R : ℝ} {v : X → ℝ}

private theorem row_le (h : RowsLe K R) (x : X) : ∑' y, K x y * v x ^ 2 ≤ R * v x ^ 2 := by
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (h.tsum_le x) (sq_nonneg _)

private theorem summable_row (h : RowsLe K R) (hv : Summable fun x => v x ^ 2) : Summable fun x => ∑' y, K x y * v x ^ 2 :=
  Summable.of_nonneg_of_le (fun x => tsum_nonneg fun y => mul_nonneg (h.nonneg x y) (sq_nonneg (v x))) (fun x => row_le h x) (hv.mul_left R)

private theorem summable_weighted (h : RowsLe K R) (hv : Summable fun x => v x ^ 2) : Summable fun p : X × X => K p.1 p.2 * v p.1 ^ 2 := by
  have h0 : 0 ≤ fun p : X × X => K p.1 p.2 * v p.1 ^ 2 := fun p => mul_nonneg (h.nonneg p.1 p.2) (sq_nonneg (v p.1))
  exact (summable_prod_of_nonneg h0).2 ⟨fun x => (h.summable x).mul_right (v x ^ 2), summable_row h hv⟩

/-- `∑ K(x,y) v(x)² ≤ R |v|²`. -/
private theorem tsum_weighted_le (h : RowsLe K R) (hv : Summable fun x => v x ^ 2) : ∑' p : X × X, K p.1 p.2 * v p.1 ^ 2 ≤ R * ∑' x, v x ^ 2 := by
  rw [(summable_weighted h hv).tsum_prod, ← tsum_mul_left]
  exact (summable_row h hv).tsum_le_tsum (fun x => row_le h x) (hv.mul_left R)

/-- **Schur's test** for a quadratic form. -/
theorem RowsLe.abs_form_le (h : RowsLe K R) (hv : Summable fun x => v x ^ 2) :
    (Summable fun p : X × X => v p.1 * K p.1 p.2 * v p.2) ∧ |∑' p : X × X, v p.1 * K p.1 p.2 * v p.2| ≤ R * ∑' x, v x ^ 2 := by
  have h1 := summable_weighted h hv
  have h2 := tsum_weighted_le h hv
  have h3 : Summable fun p : X × X => K p.1 p.2 * v p.2 ^ 2 := ((Equiv.prodComm X X).summable_iff.2 h1).congr fun p => by
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [h.symm]
  have h4 : ∑' p : X × X, K p.1 p.2 * v p.2 ^ 2 = ∑' p : X × X, K p.1 p.2 * v p.1 ^ 2 := by
    rw [← (Equiv.prodComm X X).tsum_eq fun p : X × X => K p.1 p.2 * v p.1 ^ 2]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [h.symm]
  have hb : ∀ p : X × X, ‖v p.1 * K p.1 p.2 * v p.2‖ ≤ (K p.1 p.2 * v p.1 ^ 2 + K p.1 p.2 * v p.2 ^ 2) / 2 := fun p => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (h.nonneg _ _), ← sq_abs (v p.1), ← sq_abs (v p.2)]
    linarith only [mul_nonneg (h.nonneg p.1 p.2) (sq_nonneg (|v p.1| - |v p.2|))]
  have h5 := (h1.add h3).div_const 2
  refine ⟨.of_norm_bounded h5 hb, (tsum_of_norm_bounded h5.hasSum hb).trans ?_⟩
  rw [tsum_div_const, h1.tsum_add h3, h4]
  linarith only [h2]

/-- If the rows have sums of at most one and the diagonal entries are at least `a`, the form is at least `(2a - 1)|v|²`. -/
theorem RowsLe.le_form (h : RowsLe K 1) {a : ℝ} (ha : ∀ x, a ≤ K x x) (hv : Summable fun x => v x ^ 2) : (2 * a - 1) * ∑' x, v x ^ 2 ≤ ∑' p : X × X, v p.1 * K p.1 p.2 * v p.2 := by
  classical
  have hoff : RowsLe (fun x y => if y = x then 0 else K x y) (1 - a) := by
    have e (x : X) : (fun y => if y = x then 0 else K x y) = Function.update (K x) x 0 := by
      funext y
      simp only [Function.update_apply]
    refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_, fun x => ?_⟩
    · split_ifs
      exacts [le_rfl, h.nonneg x y]
    · simp only [eq_comm (a := y), h.symm x y]
    · rw [e]
      exact (h.summable x).update x 0
    · have h1 := (h.summable x).tsum_eq_add_tsum_ite x
      have h2 := h.tsum_le x
      linarith only [h1, h2, ha x]
  obtain ⟨h1, h2⟩ := hoff.abs_form_le hv
  have hd : ∀ x, Summable fun y => if y = x then K x x * v x ^ 2 else 0 := fun x => (hasSum_ite_eq x _).summable
  have hK (x : X) : K x x ≤ 1 := ((h.summable x).le_tsum x fun y _ => h.nonneg x y).trans (h.tsum_le x)
  have hd1 : Summable fun x => K x x * v x ^ 2 := hv.of_nonneg_of_le (fun x => mul_nonneg (h.nonneg x x) (sq_nonneg _)) fun x => mul_le_of_le_one_left (sq_nonneg _) (hK x)
  have hdiag : Summable fun p : X × X => if p.2 = p.1 then K p.1 p.1 * v p.1 ^ 2 else 0 := by
    refine (summable_prod_of_nonneg fun p => ?_).2 ⟨hd, by simpa only [tsum_ite_eq] using hd1⟩
    change 0 ≤ if p.2 = p.1 then K p.1 p.1 * v p.1 ^ 2 else 0
    split_ifs
    exacts [mul_nonneg (h.nonneg _ _) (sq_nonneg _), le_rfl]
  have e : ∑' p : X × X, v p.1 * K p.1 p.2 * v p.2 =
      ∑' p : X × X, (if p.2 = p.1 then K p.1 p.1 * v p.1 ^ 2 else 0) + ∑' p : X × X, v p.1 * (if p.2 = p.1 then 0 else K p.1 p.2) * v p.2 := by
    rw [← hdiag.tsum_add h1]
    refine tsum_congr fun p => ?_
    split_ifs with hp
    · rw [hp]
      ring
    · rw [zero_add]
  have h3 : a * ∑' x, v x ^ 2 ≤ ∑' x, K x x * v x ^ 2 := by
    rw [← tsum_mul_left]
    exact (hv.mul_left a).tsum_le_tsum (fun x => mul_le_mul_of_nonneg_right (ha x) (sq_nonneg _)) hd1
  rw [e, hdiag.tsum_prod]
  simp only [tsum_ite_eq]
  linarith only [h3, (abs_le.1 h2).1]

end Phi44Eps.Proofs.SpectrumKernel
