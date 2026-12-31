module

public import SigmaModel.Proofs.Exp.WeightFactor.AnalyticLog
public import SigmaModel.Defs.Exp.Terms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Closed forms of the convergent matrix insertion sums (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

open scoped Matrix Matrix.Norms.Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def entryHom (x y : ι) : Matrix ι ι ℝ →+ ℝ where
  toFun A := A x y
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem entryHom_continuous (x y : ι) : Continuous (entryHom x y) :=
  continuous_apply_apply x y

/-- The diagonal trace series is the corresponding diagonal entry of a matrix logarithm. -/
theorem log_entry_sum (Z : Matrix ι ι ℝ) (hz : ‖Z‖ < 1) (x y : ι) :
    HasSum (fun k : ℕ => (-1 : ℝ)^k / (k+1) * (Z^(k+1)) x y)
      (NormedSpace.log (1+Z) x y) := by
  have hball : Z ∈ Metric.eball (0 : Matrix ι ι ℝ) (logSeries ℝ (Matrix ι ι ℝ)).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    have hr : (1 : ENNReal) ≤ (logSeries ℝ (Matrix ι ι ℝ)).radius :=
      one_le_logSeries_radius
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hz)
      (by rw [ENNReal.ofReal_one]; exact hr)
  have h := (logSeries ℝ (Matrix ι ι ℝ)).hasSum hball
  have h' : HasSum (fun k : ℕ => entryHom x y
        (logSeries ℝ (Matrix ι ι ℝ) k fun _ => Z))
      (entryHom x y ((logSeries ℝ (Matrix ι ι ℝ)).sum Z)) :=
    h.map (entryHom x y) (entryHom_continuous x y)
  have he : NormedSpace.log (1+Z) = (logSeries ℝ (Matrix ι ι ℝ)).sum Z := by
    rw [log_eq_logSeries_sum ℝ]
    simp
  rw [he]
  have h'' := h'.summable
  have hz₀ : entryHom x y (logSeries ℝ (Matrix ι ι ℝ) 0 fun _ => Z) = 0 := by
    simp [entryHom, logSeries_apply_eq]
  have hs := (summable_nat_add_iff 1).mpr h''
  have htail : HasSum (fun k : ℕ => entryHom x y
        (logSeries ℝ (Matrix ι ι ℝ) (k+1) fun _ => Z))
      (entryHom x y ((logSeries ℝ (Matrix ι ι ℝ)).sum Z)) := by
    have hh := h'.tsum_eq
    rw [h''.tsum_eq_zero_add, hz₀, zero_add] at hh
    rw [← hh]
    exact hs.hasSum
  convert htail using 1
  · funext k
    change (-1 : ℝ)^k / (k+1) * (Z^(k+1)) x y =
      (logSeries ℝ (Matrix ι ι ℝ) (k+1) fun _ => Z) x y
    rw [logSeries_apply_eq, Matrix.smul_apply, smul_eq_mul]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  · rfl

/-- The geometric insertion series is the inverse of the perturbed identity,
multiplied by the covariance. -/
theorem geometric_matrix_sum (Q C : Matrix ι ι ℝ) (hQ : ‖Q‖ < 1) :
    HasSum (fun k : ℕ => (-Q)^k * C) ((1 + Q)⁻¹ * C) := by
  have hn : ‖-Q‖ < 1 := by simpa using hQ
  have hu := isUnit_one_sub_of_norm_lt_one hn
  have h := hasSum_geom_series_inverse (-Q) hn
  have he : (1 - -Q)⁻¹ = Ring.inverse (1 - -Q) :=
    Matrix.inv_eq_right_inv (Ring.mul_inverse_cancel _ hu)
  rw [← he, sub_neg_eq_add] at h
  exact h.mul_right C

/-- The geometric formula read at a single matrix entry. -/
theorem geometric_entry_sum (Q C : Matrix ι ι ℝ) (hQ : ‖Q‖ < 1) (x y : ι) :
    HasSum (fun k : ℕ => ((-Q)^k * C) x y) (((1 + Q)⁻¹ * C) x y) :=
  (geometric_matrix_sum Q C hQ).map (entryHom x y) (entryHom_continuous x y)

theorem traceTerm_sum (C N : Matrix ι ι ℝ) (h : ‖C*N‖ < 1) (x : ι) :
    HasSum (fun k : ℕ => traceTerm C N k x) (NormedSpace.log (1+C*N) x x / 2) := by
  have hs := (log_entry_sum (C*N) h x x).mul_left (1/2 : ℝ)
  convert hs using 1
  · funext k
    unfold traceTerm
    have hk : (↑k + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  · ring

/-- The tangent contraction is linear in the insertion matrix. -/
@[expose] noncomputable def tangentEval {n : ℕ} (b : ℝ) (H K : Matrix ι ι ℝ)
    (T z : ι → Amb n) (x : ι) : ℝ :=
  -(b/2) * ∑ y, ∑ w, ∑ w', K w w' *
    inner ℝ (H x w • tang (T x) (T w)) (z x) *
    inner ℝ (H y w' • tang (T y) (T w')) (z y)

/-- Replacing the geometric sum by its inverse evaluates the entire tangent series. -/
theorem tangentTerm_sum {n : ℕ} (b : ℝ) (H C N : Matrix ι ι ℝ)
    (T : ι → Sph n) (z : ι → Amb n) (x : ι) (h : ‖C*N‖ < 1) :
    (∑' k : ℕ, tangentTerm b H C N T z k x) =
      tangentEval b H ((1+C*N)⁻¹*C) (fun i => (T i : Amb n)) z x := by
  let a (w : ι) := inner ℝ (H x w • tang (T x : Amb n) (T w)) (z x)
  let c (y w' : ι) := inner ℝ (H y w' • tang (T y : Amb n) (T w')) (z y)
  let f (y w w' : ι) (k : ℕ) := ((-(C*N))^k*C) w w' * a w * c y w'
  have hs (y w w' : ι) : Summable (f y w w') :=
    ((geometric_entry_sum (C*N) C h w w').summable.mul_right _).mul_right _
  have hs₁ (y w : ι) : Summable (fun k => ∑ w', f y w w' k) :=
    summable_sum fun _ _ => hs _ _ _
  have hs₂ (y : ι) : Summable (fun k => ∑ w, ∑ w', f y w w' k) :=
    summable_sum fun _ _ => hs₁ _ _
  change (∑' k, -(b/2) * (∑ y, ∑ w, ∑ w', f y w w' k)) = _
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun y _ => hs₂ y)]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [Summable.tsum_finsetSum (fun w _ => hs₁ y w)]
  apply Finset.sum_congr rfl
  intro w _
  rw [Summable.tsum_finsetSum (fun w' _ => hs y w w')]
  apply Finset.sum_congr rfl
  intro w' _
  simp only [f, tsum_mul_right, (geometric_entry_sum (C*N) C h w w').tsum_eq]
  rfl

end SigmaModel.WeightFactor

