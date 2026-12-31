module

public import KPZ.Defs.Sec08
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Sec09a.SampledInterval.Height
import Mathlib.Tactic.FieldSimp
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels

/-!
# Doubled diffusivity at equally spaced cuts

The density ratio in Step 2 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

/-- Equally spaced cut times, including the two ends. -/
@[expose] public def partitionTimes (s : ℝ) (k : ℕ) (j : Fin (k + 2)) : ℝ :=
  (j : ℝ) * s

public theorem partitionTimes_zero (s : ℝ) (k : ℕ) : partitionTimes s k 0 = 0 := by
  simp [partitionTimes]

public theorem partitionTimes_last (s : ℝ) (k : ℕ) :
    partitionTimes s k (Fin.last (k + 1)) = (↑(k + 1) : ℝ) * s := rfl

public theorem partitionTimes_step (s : ℝ) {k : ℕ} (j : Fin (k + 1)) :
    partitionTimes s k j.succ - partitionTimes s k j.castSucc = s := by
  simp only [partitionTimes, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

public theorem partitionTimes_strictMono {s : ℝ} (hs : 0 < s) (k : ℕ) :
    StrictMono (partitionTimes s k) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) hs

private theorem lintegral_cutDensity {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : StrictMono r)
    (x y : Plane) :
    (∫⁻ z, ENNReal.ofReal (bridgeCutDensity r x y z)) = 1 := by
  have H := CutsProof.bridge_cut_integral_density r hr x y
    (fun _ _ => 1) (fun _ => measurable_const) (fun _ => 1) measurable_const
  simpa only [lintegral_one, measure_univ, Finset.prod_const_one, mul_one] using H.symm

private theorem log_density {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : StrictMono r)
    (z : Fin k → Plane) :
    Real.log (bridgeCutDensity r 0 0 z) =
      (∑ j : Fin (k + 1), Real.log (heatKernel (r j.succ - r j.castSucc)
        (cutPositions 0 0 z j.succ - cutPositions 0 0 z j.castSucc))) -
      Real.log (heatKernel (r (Fin.last (k + 1)) - r 0) 0) := by
  have hstep (j : Fin (k + 1)) : 0 < r j.succ - r j.castSucc :=
    sub_pos.mpr (hr (Fin.castSucc_lt_succ (i := j)))
  have ht : 0 < r (Fin.last (k + 1)) - r 0 := by
    apply sub_pos.mpr (hr ?_)
    change 0 < k + 1
    omega
  simp only [bridgeCutDensity, sub_self]
  rw [Real.log_div (Finset.prod_ne_zero_iff.mpr fun j _ =>
    (KPZ.Foundations.HeightHeat.kernel_pos (hstep j) _).ne')
    (KPZ.Foundations.HeightHeat.kernel_pos ht _).ne', Real.log_prod (fun j _ =>
    (KPZ.Foundations.HeightHeat.kernel_pos (hstep j) _).ne')]

private theorem log_heatKernel_double {s : ℝ} (hs : 0 < s) (x : Plane) :
    Real.log (heatKernel (2 * s) x) - Real.log (heatKernel s x) =
      ‖x‖ ^ 2 / (4 * s) - Real.log 2 := by
  rw [KPZ.log_heatKernel (by positivity), KPZ.log_heatKernel hs,
    show 2 * Real.pi * (2 * s) = 2 * (2 * Real.pi * s) by ring,
    Real.log_mul (by norm_num) (by positivity)]
  ring

public theorem doubled_cutDensity {k : ℕ} {s : ℝ} (hs : 0 < s) (z : Fin k → Plane) :
    let r := partitionTimes s k
    let r₂ := fun j => 2 * r j
    ENNReal.ofReal (bridgeCutDensity r₂ 0 0 z) / ENNReal.ofReal (bridgeCutDensity r 0 0 z) =
      ENNReal.ofReal (Real.exp ((∑ j : Fin (k + 1),
          ‖cutPositions 0 0 z j.succ - cutPositions 0 0 z j.castSucc‖ ^ 2) / (4 * s) -
        k * Real.log 2)) := by
  dsimp only
  let r := partitionTimes s k
  let r₂ := fun j => 2 * r j
  have hr : StrictMono r := partitionTimes_strictMono hs k
  have hr₂ : StrictMono r₂ := fun _ _ h => mul_lt_mul_of_pos_left (hr h) (by norm_num)
  have he (j : Fin (k + 1)) : r₂ j.succ - r₂ j.castSucc = 2 * s := by
    dsimp only [r₂]
    rw [← mul_sub, partitionTimes_step]
  have hT : 0 < r (Fin.last (k + 1)) - r 0 := by
    change 0 < partitionTimes s k (Fin.last (k + 1)) - partitionTimes s k 0
    rw [partitionTimes_last, partitionTimes_zero, sub_zero]
    positivity
  have hT₂ : r₂ (Fin.last (k + 1)) - r₂ 0 = 2 * (r (Fin.last (k + 1)) - r 0) := by
    dsimp only [r₂]; ring
  have hp := CutsProof.bridgeCutDensity_pos r hr 0 0 z
  have hp₂ := CutsProof.bridgeCutDensity_pos r₂ hr₂ 0 0 z
  change ENNReal.ofReal (bridgeCutDensity r₂ 0 0 z) / ENNReal.ofReal (bridgeCutDensity r 0 0 z) = _
  rw [← ENNReal.ofReal_div_of_pos hp]
  congr 1
  apply Real.log_injOn_pos (div_pos hp₂ hp) (Real.exp_pos _)
  rw [Real.log_div hp₂.ne' hp.ne', Real.log_exp, log_density r₂ hr₂, log_density r hr,
    hT₂]
  have hd (j : Fin (k + 1)) : r j.succ - r j.castSucc = s := partitionTimes_step s j
  simp_rw [he, hd]
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, log_heatKernel_double hT]
  simp_rw [log_heatKernel_double hs]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    zero_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Finset.sum_div]
  ring

public theorem doubled_cutDensity_normalized (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫⁻ z, ENNReal.ofReal (bridgeCutDensity (fun j => 2 * partitionTimes s k j) 0 0 z)) = 1 :=
  lintegral_cutDensity _ (fun _ _ h => mul_lt_mul_of_pos_left
    (partitionTimes_strictMono hs k h) (by norm_num)) 0 0

end KPZ.Partition
