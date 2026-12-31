module

public import SigmaModel.Statements.Euclid.Flow
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Dyadic mesh approximation
P2:L2570, L2635. Rounding down and consistency of the mesh.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology NNReal

namespace SigmaModel.EuclidNoiseProof

noncomputable section

def meshIndex (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(2 : ℝ)^n * (t : ℝ)⌋₊

def meshTime (n : ℕ) (t : ℝ≥0) : ℝ := (meshIndex n t : ℝ) / 2^n

theorem meshIndex_le (n : ℕ) (t : ℝ≥0) :
    (meshIndex n t : ℝ) ≤ (2 : ℝ)^n * (t : ℝ) := by
  exact Nat.floor_le (by positivity)

theorem meshIndex_lt (n : ℕ) (t : ℝ≥0) :
    (2 : ℝ)^n * (t : ℝ) < (meshIndex n t : ℝ) + 1 := by
  exact Nat.lt_floor_add_one _

theorem meshIndex_succ (n : ℕ) (t : ℝ≥0) :
    meshIndex (n+1) t = 2 * meshIndex n t ∨
      meshIndex (n+1) t = 2 * meshIndex n t + 1 := by
  have h₁ := meshIndex_le n t
  have h₂ := meshIndex_lt n t
  have h₃ := meshIndex_le (n+1) t
  have h₄ := meshIndex_lt (n+1) t
  rw [pow_succ] at h₃ h₄
  have ha : (2 * meshIndex n t : ℕ) ≤ meshIndex (n+1) t := by
    by_contra! h
    have hh : meshIndex (n+1) t + 1 ≤ 2 * meshIndex n t := by omega
    have hh' : (meshIndex (n+1) t : ℝ) + 1 ≤ 2 * (meshIndex n t : ℝ) := by exact_mod_cast hh
    linarith
  have hb : meshIndex (n+1) t ≤ 2 * meshIndex n t + 1 := by
    by_contra! h
    have hh : 2 * meshIndex n t + 2 ≤ meshIndex (n+1) t := by omega
    have hh' : 2 * (meshIndex n t : ℝ) + 2 ≤ (meshIndex (n+1) t : ℝ) := by exact_mod_cast hh
    linarith
  omega

theorem meshIndex_bound (n M : ℕ) (t : ℝ≥0) (ht : (t : ℝ) ≤ M) :
    meshIndex n t ≤ M * 2^n := by
  have h := (meshIndex_le n t).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_comm] at h
  exact_mod_cast h

theorem meshTime_nonneg (n : ℕ) (t : ℝ≥0) : 0 ≤ meshTime n t := by
  unfold meshTime
  positivity

theorem meshTime_le (n : ℕ) (t : ℝ≥0) : meshTime n t ≤ t := by
  unfold meshTime
  rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using meshIndex_le n t

theorem meshTime_tendsto (t : ℝ≥0) :
    Tendsto (fun n => meshTime n t) atTop (𝓝 (t : ℝ)) := by
  have h (n : ℕ) : (t : ℝ) - (1/2 : ℝ)^n ≤ meshTime n t := by
    unfold meshTime
    rw [le_div_iff₀ (by positivity)]
    have hh := meshIndex_lt n t
    rw [sub_mul, ← mul_pow] 
    norm_num
    linarith
  have hl : Tendsto (fun n => (t : ℝ) - (1/2 : ℝ)^n) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds h
    (fun n => meshTime_le n t)

theorem meshIndex_measurable (n : ℕ) : Measurable (meshIndex n) := by
  unfold meshIndex
  fun_prop

theorem meshIndex_mono (n : ℕ) : Monotone (meshIndex n) := fun s t h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity))

theorem meshIndex_adjacent (n : ℕ) (s t : ℝ≥0)
    (h : |(s : ℝ) - (t : ℝ)| < (1/2 : ℝ)^n) :
    meshIndex n s ≤ meshIndex n t + 1 ∧ meshIndex n t ≤ meshIndex n s + 1 := by
  have hh : |(2 : ℝ)^n * (s : ℝ) - (2 : ℝ)^n * (t : ℝ)| < 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ < (2 : ℝ)^n * (1/2 : ℝ)^n := mul_lt_mul_of_pos_left h (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have h₁ := meshIndex_le n s
  have h₂ := meshIndex_lt n s
  have h₃ := meshIndex_le n t
  have h₄ := meshIndex_lt n t
  rw [abs_lt] at hh
  constructor
  · by_contra! hc
    have h' : meshIndex n t + 2 ≤ meshIndex n s := by omega
    have hh' : (meshIndex n t : ℝ) + 2 ≤ (meshIndex n s : ℝ) := by exact_mod_cast h'
    linarith
  · by_contra! hc
    have h' : meshIndex n s + 2 ≤ meshIndex n t := by omega
    have hh' : (meshIndex n s : ℝ) + 2 ≤ (meshIndex n t : ℝ) := by exact_mod_cast h'
    linarith

end
end SigmaModel.EuclidNoiseProof
