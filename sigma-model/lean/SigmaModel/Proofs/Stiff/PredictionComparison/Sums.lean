module

public import SigmaModel.Statements.Pred.Prediction
public import SigmaModel.Proofs.Pred.Supremum.Difference
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Sums used by `GridPredictionComparison`, P2:L2908–2910, L2926
The exponential sum of the plane at length scale `L`, weighted `ℓ²` data from a pointwise
exponential bound, and the action of a matrix in divergence form on a bounded function. -/

public section

namespace SigmaModel.GridPredictionComparison

open SigmaModel.Pred SigmaModel.PredSup

private theorem int_exp_sum {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) ∧
      (∑' n : ℤ, Real.exp (-c * |(n : ℝ)|)) ≤ 2 / c + 2 := by
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hpos (n : ℕ) : Real.exp (-c * |((n : ℤ) : ℝ)|) = r ^ n := by
    rw [hr, ← Real.exp_nat_mul, Int.cast_natCast, Nat.abs_cast]
    congr 1
    ring
  have hneg (n : ℕ) : Real.exp (-c * |((-(n + 1 : ℤ)) : ℝ)|) = r ^ n * r := by
    rw [abs_neg, abs_of_nonneg (by positivity), hr, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h₁ : HasSum (fun n : ℕ => Real.exp (-c * |((n : ℤ) : ℝ)|)) (1 - r)⁻¹ := by
    simp only [hpos]
    exact hasSum_geometric_of_lt_one hr0 hr1
  have h₂ : HasSum (fun n : ℕ => Real.exp (-c * |(((-(n + 1 : ℤ)) : ℤ) : ℝ)|))
      ((1 - r)⁻¹ * r) := by
    have e (n : ℕ) : Real.exp (-c * |(((-(n + 1 : ℤ)) : ℤ) : ℝ)|) = r ^ n * r := by
      rw [← hneg]
      push_cast
      rfl
    simp only [e]
    exact (hasSum_geometric_of_lt_one hr0 hr1).mul_right r
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) h₁ h₂
  refine ⟨h.summable, h.tsum_eq.le.trans ?_⟩
  have h1r : c / (1 + c) ≤ 1 - r := by
    have h1 := Real.add_one_le_exp c
    have h2 : r ≤ 1 / (1 + c) := by
      rw [hr, Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith)
    have e : c / (1 + c) = 1 - 1 / (1 + c) := by field_simp; ring
    linarith
  have hinv : (1 - r)⁻¹ ≤ (1 + c) / c := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) h1r
  have h0 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
  have e : 2 / c + 2 = (1 + c) / c + (1 + c) / c := by field_simp; ring
  rw [e]
  exact add_le_add hinv ((mul_le_of_le_one_right h0 hr1.le).trans hinv)

/-- The exponential sum of the plane at length scale `L` is of order `L²`. -/
theorem lattice_sum {b : ℝ} (hb : 0 < b) :
    ∃ S : ℝ, 0 < S ∧ ∀ L : ℕ, 1 ≤ L → ∀ z : Lattice,
      Summable (fun x : Lattice => Real.exp (-b * stepNorm (x - z) / L)) ∧
      (∑' x : Lattice, Real.exp (-b * stepNorm (x - z) / L)) ≤ S * (L : ℝ) ^ 2 := by
  refine ⟨(2 / b + 2) ^ 2, by positivity, fun L hL z => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨hs, hle⟩ := int_exp_sum (div_pos hb hL0)
  set f := fun n : ℤ => Real.exp (-(b / L) * |(n : ℝ)|) with hf
  have hf0 : 0 ≤ f := fun _ => (Real.exp_pos _).le
  have hp : Summable (fun p : ℤ × ℤ => f p.1 * f p.2) := hs.mul_of_nonneg hs hf0 hf0
  let e : Lattice ≃ ℤ × ℤ := (Equiv.subRight z).trans (finTwoArrowEquiv ℤ)
  have he (x : Lattice) : Real.exp (-b * stepNorm (x - z) / L) = f (e x).1 * f (e x).2 := by
    have hn : (stepNorm (x - z) : ℝ) = |(((x - z) 0 : ℤ) : ℝ)| + |(((x - z) 1 : ℤ) : ℝ)| := by
      simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    change _ = Real.exp (-(b / L) * |(((x - z) 0 : ℤ) : ℝ)|) *
      Real.exp (-(b / L) * |(((x - z) 1 : ℤ) : ℝ)|)
    rw [← Real.exp_add, hn]
    congr 1
    ring
  simp only [he]
  refine ⟨e.summable_iff.2 hp, ?_⟩
  rw [e.tsum_eq fun p : ℤ × ℤ => f p.1 * f p.2, ← hs.tsum_mul_tsum hs hp, ← pow_two]
  have h0 : 0 ≤ ∑' n, f n := tsum_nonneg hf0
  have h1 : (∑' n, f n) ≤ (2 / b + 2) * L := by
    refine hle.trans ?_
    have e : 2 / (b / L) + 2 = 2 / b * L + 2 := by field_simp
    rw [e, add_mul]
    linarith
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 h1 2

/-- Weighted data from a pointwise bound and the square sum of its profile. -/
theorem data_of_decay {X : Type} {pos : X → Lattice} {χ : Lattice → ℝ} {f : X → ℝ}
    {p : X → ℝ} {M N : ℝ} (hM : 0 ≤ M) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (hp : Summable p) (hsum : (∑' x, p x) ≤ N ^ 2) (hf : ∀ x, |χ (pos x) * f x| ≤ M * p x)
    (hN : 0 ≤ N) : WeightedData pos χ f (M * N) M := by
  have hsq (x : X) : (χ (pos x) * f x) ^ 2 ≤ M ^ 2 * p x := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    rw [sq_abs, mul_pow M] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [pow_two]
    exact mul_le_of_le_one_right (hp0 x) (hp1 x)
  have hs : Summable (fun x => (χ (pos x) * f x) ^ 2) :=
    (hp.mul_left (M ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hsq
  have := hN
  refine ⟨hs, (hs.tsum_le_tsum hsq (hp.mul_left _)).trans ?_, fun x => ?_⟩
  · rw [tsum_mul_left, mul_pow]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  · exact (hf x).trans (mul_le_of_le_one_right hM (hp1 x))

/-- A matrix in divergence form acts on a bounded function as the divergence of the edge
matrix applied to the gradient. -/
theorem divergence_action {D : Lattice → Lattice → ℝ} {J : Edge → Edge → ℝ} {r U : ℝ}
    (hD : DivergenceForm D J) (hJ : RowMass J r) {u : Lattice → ℝ} (hU : ∀ x, |u x| ≤ U)
    (x : Lattice) : action D u x = div (action J (grad u)) x := by
  have hUn : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  have hr : 0 ≤ r := (tsum_nonneg fun _ => abs_nonneg _).trans (hJ (0, 0)).2
  have hJD := rowMass_mul (by norm_num : (0 : ℝ) ≤ 2) hJ rowMass_difference
  rw [divergence_kernel hD, action_assoc rowMass_transpose_difference hJD hUn hU]
  have h : action (kerMul J difference) u = action J (grad u) := by
    funext e
    rw [action_assoc hJ rowMass_difference hUn hU]
    congr 1
    funext e'
    exact difference_action u e'
  rw [h]
  exact transpose_difference_action _ x

end SigmaModel.GridPredictionComparison
