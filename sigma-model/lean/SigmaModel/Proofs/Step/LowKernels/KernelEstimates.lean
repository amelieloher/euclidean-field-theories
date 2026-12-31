module

public import SigmaModel.Proofs.Exp.Energy.KernelCut
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! Weighted cut and pointwise comparison estimates for LowKernelRows (L2040–L2055). -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical

/-- Discarded entries retain half the exponential rate and gain an exponential tail. -/
theorem discard_weighted {I J : Type} {d : I → J → ℝ} {P : I → J → Prop}
    {A : I → J → ℝ} {a B R : ℝ} (ha : 0 ≤ a)
    (h : KernelLe d (2 * a) A B B) (hP : ∀ i j, ¬ P i j → R ≤ d i j) :
    KernelLe d a (fun i j => (if P i j then A i j else 0) - A i j)
      (B * Real.exp (-a * R)) (B * Real.exp (-a * R)) := by
  have hle (i : I) (j : J) :
      Real.exp (a * d i j) * ‖(if P i j then A i j else 0) - A i j‖ ≤
        Real.exp (-a * R) * (Real.exp (2 * a * d i j) * ‖A i j‖) := by
    by_cases hp : P i j
    · simp only [hp, ite_true, sub_self, norm_zero, mul_zero]
      positivity
    · simp only [hp, ite_false, zero_sub, norm_neg]
      rw [← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left (hP i j hp) ha])) (norm_nonneg _)
  constructor
  · intro i
    have hs := ((h.1 i).1.mul_left (Real.exp (-a * R))).of_nonneg_of_le
      (fun _ => by positivity) (hle i)
    refine ⟨hs, (hs.tsum_le_tsum (hle i) ((h.1 i).1.mul_left _)).trans ?_⟩
    rw [tsum_mul_left, mul_comm B]
    exact mul_le_mul_of_nonneg_left (h.1 i).2 (Real.exp_nonneg _)
  · intro j
    have hs := ((h.2 j).1.mul_left (Real.exp (-a * R))).of_nonneg_of_le
      (fun _ => by positivity) (fun i => hle i j)
    refine ⟨hs, (hs.tsum_le_tsum (fun i => hle i j) ((h.2 j).1.mul_left _)).trans ?_⟩
    rw [tsum_mul_left, mul_comm B]
    exact mul_le_mul_of_nonneg_left (h.2 j).2 (Real.exp_nonneg _)

/-- Entry estimate from a weighted row bound. -/
theorem kernel_entry {I J : Type} {d : I → J → ℝ} {A : I → J → ℝ} {a B C : ℝ}
    (h : KernelLe d a A B C) (i : I) (j : J) :
    |A i j| ≤ B * Real.exp (-a * d i j) := by
  have he := ((h.1 i).1.le_tsum j (fun _ _ => by positivity)).trans (h.1 i).2
  rw [Real.norm_eq_abs] at he
  calc
    |A i j| = Real.exp (-a * d i j) * (Real.exp (a * d i j) * |A i j|) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ _ := by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)

/-- Exponential pointwise bounds imply two-sided kernel bounds at half the rate. -/
theorem plane_kernel_of_entry {A : Lattice → Lattice → ℝ} {a B : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B)
    (h : ∀ x y, |A x y| ≤ B * Real.exp (-(2 * a) * Periods.plane.dist x y)) :
    KernelLe Periods.plane.dist a A
      (B * DriftHighPrediction.latticeExpSum a) (B * DriftHighPrediction.latticeExpSum a) := by
  have he (x y : Lattice) :
      Real.exp (a * Periods.plane.dist x y) * ‖A x y‖ ≤
        B * Real.exp (-a * Periods.plane.dist x y) := by
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h x y) (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  constructor
  · intro x
    obtain ⟨hs, hb⟩ := DriftHighPrediction.dist_exp_mass Periods.plane ha x
    have ht := (hs.mul_left B).of_nonneg_of_le (fun _ => by positivity) (he x)
    refine ⟨ht, (ht.tsum_le_tsum (he x) (hs.mul_left B)).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb hB
  · intro y
    obtain ⟨hs, hb⟩ := DriftHighPrediction.dist_exp_mass Periods.plane ha y
    have hle (x : Lattice) :
        Real.exp (a * Periods.plane.dist x y) * ‖A x y‖ ≤
          B * Real.exp (-a * Periods.plane.dist y x) := by
      rw [← ObsEnergy.dist_symm Periods.plane x y]
      exact he x y
    have ht := (hs.mul_left B).of_nonneg_of_le (fun _ => by positivity) hle
    refine ⟨ht, (ht.tsum_le_tsum hle (hs.mul_left B)).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb hB

end SigmaModel.LowKernelEstimates
