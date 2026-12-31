module

public import SigmaModel.Proofs.Cost.Budget.SeriesTools
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The refinement sum in FieldIncrementValues, L8139–L8142. -/

public section

namespace SigmaModel.FieldIncrementValuesAux

/-- A logarithmically truncated geometric sum with a square-root weight. -/
theorem refinement_sum : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ k : ℕ,
    (∑ v ∈ Finset.range k, Real.sqrt (1 + (v : ℝ)) *
      min 1 ((1 / 2 : ℝ) ^ v * x)) ≤ C * (1 + Real.log x) ^ (3 / 2 : ℝ) := by
  let a (v : ℕ) : ℝ := (1 / 2 : ℝ) ^ v * (1 + (v : ℝ))
  have ha : Summable a := by
    have h := CostBudget.summable_geometric_affine_rpow
      (ρ := 1 / 2) (c := 1) (a := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h.of_nonneg_of_le (fun v => by positivity) fun v => ?_
    simp only [Real.rpow_one, one_mul, a]
    gcongr
    linarith
  let D := ∑' v, a v
  have hD : 0 ≤ D := tsum_nonneg fun v => by positivity
  let K : ℝ := 2 + (Real.log 2)⁻¹
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by positivity
  refine ⟨(1 + D) * K ^ (3 / 2 : ℝ), by positivity, ?_⟩
  intro x hx k
  let N := ⌈Real.log x / Real.log 2⌉₊
  have hx' : 0 < x := by linarith
  have hlx := Real.log_nonneg hx
  have hN : Real.log x / Real.log 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hNx : x ≤ (2 : ℝ) ^ N := by
    apply (Real.strictMonoOn_log.le_iff_le hx'
      (show (2 : ℝ) ^ N ∈ Set.Ioi 0 from pow_pos (by norm_num) _)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog).mp hN
  have hNbound : 1 + (N : ℝ) ≤ K * (1 + Real.log x) := by
    have h := Nat.ceil_lt_add_one (div_nonneg hlx hlog.le)
    change (N : ℝ) < Real.log x / Real.log 2 + 1 at h
    dsimp [K]
    rw [div_eq_mul_inv] at h
    nlinarith [inv_pos.mpr hlog, mul_nonneg hlx (inv_nonneg.mpr hlog.le)]
  let b (v : ℕ) := Real.sqrt (1 + (v : ℝ)) * min 1 ((1 / 2 : ℝ) ^ v * x)
  have hb (v : ℕ) : 0 ≤ b v := by
    exact mul_nonneg (Real.sqrt_nonneg _) (le_min zero_le_one (by positivity))
  have hhead : (∑ v ∈ Finset.range N, b v) ≤ (1 + (N : ℝ)) *
      Real.sqrt (1 + (N : ℝ)) := by
    calc
      _ ≤ ∑ _v ∈ Finset.range N, Real.sqrt (1 + (N : ℝ)) := by
        refine Finset.sum_le_sum fun v hv => ?_
        dsimp [b]
        calc
          _ ≤ Real.sqrt (1 + (v : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)
          _ ≤ _ := by
            simp only [mul_one]
            gcongr
            exact_mod_cast (Finset.mem_range.mp hv).le
      _ ≤ _ := by simp; nlinarith [Real.sqrt_nonneg (1 + (N : ℝ))]
  have htail (v : ℕ) : b (N + v) ≤ Real.sqrt (1 + (N : ℝ)) * a v := by
    have hdecay : (1 / 2 : ℝ) ^ N * x ≤ 1 := by
      calc
        _ ≤ (1 / 2 : ℝ) ^ N * 2 ^ N := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    have hs : Real.sqrt (1 + ((N + v : ℕ) : ℝ)) ≤
        Real.sqrt (1 + (N : ℝ)) * (1 + (v : ℝ)) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) v),
        mul_nonneg (show 0 ≤ 1 + (N : ℝ) by positivity) (sq_nonneg (v : ℝ))]
    calc
      _ ≤ Real.sqrt (1 + ((N + v : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ (N + v) * x) :=
        mul_le_mul_of_nonneg_left (min_le_right 1 ((1 / 2 : ℝ) ^ (N + v) * x)) (Real.sqrt_nonneg _)
      _ ≤ (Real.sqrt (1 + (N : ℝ)) * (1 + (v : ℝ))) * ((1 / 2 : ℝ) ^ v) := by
        apply mul_le_mul hs _ (by positivity) (by positivity)
        rw [pow_add, mul_right_comm]
        simpa using mul_le_mul_of_nonneg_right hdecay
          (pow_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num) v)
      _ = _ := by simp [a]; ring
  have hsum : (∑ v ∈ Finset.range k, b v) ≤
      (1 + (N : ℝ) + D) * Real.sqrt (1 + (N : ℝ)) := by
    calc
      _ ≤ ∑ v ∈ Finset.range (N + k), b v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun v _ _ => hb v)
      _ = (∑ v ∈ Finset.range N, b v) + ∑ v ∈ Finset.range k, b (N + v) := by
        rw [Finset.sum_range_add]
      _ ≤ (1 + (N : ℝ)) * Real.sqrt (1 + (N : ℝ)) +
          Real.sqrt (1 + (N : ℝ)) * D := by
        apply add_le_add hhead
        calc
          _ ≤ ∑ v ∈ Finset.range k, Real.sqrt (1 + (N : ℝ)) * a v :=
            Finset.sum_le_sum fun v _ => htail v
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (ha.sum_le_tsum _ fun v _ => by positivity) (Real.sqrt_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ (1 + (N : ℝ) + D) * Real.sqrt (1 + (N : ℝ)) := hsum
    _ ≤ (1 + D) * (1 + (N : ℝ)) * Real.sqrt (1 + (N : ℝ)) := by
      gcongr
      nlinarith
    _ = (1 + D) * (1 + (N : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_assoc]
      congr 1
      nth_rw 1 [← Real.rpow_one (1 + (N : ℝ))]
      rw [← Real.rpow_add (by positivity)]
      norm_num
    _ ≤ _ := by
      rw [mul_assoc, ← Real.mul_rpow hK.le (by positivity)]
      gcongr

end SigmaModel.FieldIncrementValuesAux
