module

public import KPZ.Proofs.Sec09b.Partition.Maxima
import KPZ.Proofs.Sec09b.Partition.BridgeMoment
import KPZ.Proofs.Sec09b.Partition.DoubleDensity
import KPZ.Proofs.Sec08.Cuts.Bridge

/-!
# Free path exponential moment on a short partition

The bound in Step 3 of the proof of Lemma 9.19. Disintegrate at the cuts and
absorb the exponential cost of the increments into the doubled heat kernels.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

/-- Sum of the squared maximum displacements of the segments. -/
@[expose] public noncomputable def partitionMaxima (s : ℝ) (n : ℕ) (X : Path) : ℝ :=
  ∑ j ∈ Finset.range n, maxDisplacement (j * s) ((j + 1) * s) X ^ 2

public theorem continuous_partitionMaxima (s : ℝ) (n : ℕ) :
    Continuous (partitionMaxima s n) :=
  continuous_finsetSum _ fun _ _ => (continuous_maxDisplacement _ _).pow 2

public theorem partitionMaxima_nonneg (s : ℝ) (n : ℕ) (X : Path) :
    0 ≤ partitionMaxima s n X := Finset.sum_nonneg fun _ _ => sq_nonneg _

public theorem free_partition_exp_moment :
    ∃ lam C : ℝ, 0 < lam ∧ 0 < C ∧ ∀ s : ℝ, 4 ≤ s → s ≤ 8 → ∀ n : ℕ, 1 ≤ n →
      (∫⁻ X, ENNReal.ofReal (Real.exp (lam * partitionMaxima s n X)) ∂bridge 0 (n * s) 0 0) ≤
        ENNReal.ofReal (Real.exp (C * n * s)) := by
  obtain ⟨lam, K, hlam, hlam₁, hK, hshort⟩ := short_bridge_exp_moment
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨lam, 2 * K, hlam, by positivity, ?_⟩
  intro s hs hs₁ n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let r := partitionTimes s k
  let r₂ := fun j => 2 * r j
  have hr0 : r 0 = 0 := partitionTimes_zero s k
  have hrt : r (Fin.last (k + 1)) = (↑(k + 1) : ℝ) * s := rfl
  have hs₀ : 0 < s := by linarith
  have hr : StrictMono r := partitionTimes_strictMono hs₀ k
  have hstep (j : Fin (k + 1)) : r j.succ - r j.castSucc = s := partitionTimes_step s j
  let W (j : Fin (k + 1)) (X : Path) :=
    ENNReal.ofReal (Real.exp (lam * maxDisplacement (r j.castSucc) (r j.succ) X ^ 2))
  have hW (j : Fin (k + 1)) : Measurable (W j) :=
    (measurable_const.mul ((continuous_maxDisplacement _ _).measurable.pow_const 2)).exp.ennreal_ofReal
  have hsplit := CutsProof.bridge_cut_integral_density r hr 0 0 W hW (fun _ => 1) measurable_const
  simp only [hr0, hrt, mul_one] at hsplit
  have hWprod (X : Path) : ∏ j : Fin (k + 1), W j (Path.clamp (r j.castSucc) (r j.succ) X) =
      ENNReal.ofReal (Real.exp (lam * partitionMaxima s (k + 1) X)) := by
    simp only [W]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      ← Finset.mul_sum]
    congr 3
    rw [partitionMaxima, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [maxDisplacement_clamp (hr (Fin.castSucc_lt_succ (i := j))).le]
    simp only [r, partitionTimes, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  simp_rw [hWprod] at hsplit
  rw [hsplit]
  let q (z : Fin k → Plane) := ENNReal.ofReal (bridgeCutDensity r 0 0 z)
  let q₂ (z : Fin k → Plane) := ENNReal.ofReal (bridgeCutDensity r₂ 0 0 z)
  let D (z : Fin k → Plane) (j : Fin (k + 1)) :=
    ‖cutPositions 0 0 z j.succ - cutPositions 0 0 z j.castSucc‖ ^ 2
  have hlams : 2 * lam ≤ (4 * s)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hlam₁ hs₀.le, hs₁]
  have hpoint (z : Fin k → Plane) :
      q z * (∏ j : Fin (k + 1), ∫⁻ X, W j X ∂bridge (r j.castSucc) (r j.succ)
        (cutPositions 0 0 z j.castSucc) (cutPositions 0 0 z j.succ)) ≤
      ENNReal.ofReal (K ^ (k + 1) * 2 ^ k) * q₂ z := by
    calc
      _ ≤ q z * ∏ j : Fin (k + 1), ENNReal.ofReal (K * Real.exp (2 * lam * D z j)) := by
        gcongr with j
        exact hshort _ _ (hr (Fin.castSucc_lt_succ (i := j))) (by rwa [hstep]) _ _
      _ ≤ q z * ENNReal.ofReal (K ^ (k + 1) * Real.exp ((∑ j, D z j) / (4 * s))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
          ← Real.exp_sum, ← Finset.mul_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right hlams (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by
        have hq : q z ≠ 0 := (ENNReal.ofReal_pos.2 (CutsProof.bridgeCutDensity_pos r hr 0 0 z)).ne'
        have hd := doubled_cutDensity hs₀ z
        change q₂ z / q z = ENNReal.ofReal (Real.exp ((∑ j, D z j) / (4 * s) - k * Real.log 2)) at hd
        have hh : ENNReal.ofReal (Real.exp ((∑ j, D z j) / (4 * s) - k * Real.log 2)) *
            q z = q₂ z := by rw [← hd, ENNReal.div_mul_cancel hq ENNReal.ofReal_ne_top]
        have hp : Real.exp ((k : ℝ) * Real.log 2) = 2 ^ k := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        have he : K ^ (k + 1) * Real.exp ((∑ j, D z j) / (4 * s)) =
            (K ^ (k + 1) * 2 ^ k) * Real.exp ((∑ j, D z j) / (4 * s) - k * Real.log 2) := by
          rw [← hp, mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [he, ENNReal.ofReal_mul (by positivity), ← hh]
        ac_rfl
  have hq₂m : Measurable q₂ :=
    (CutsProof.measurable_bridgeCutDensity r₂ 0 0).ennreal_ofReal
  have hq₂i : (∫⁻ z, q₂ z) = 1 := doubled_cutDensity_normalized k hs₀
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul _ hq₂m, hq₂i, mul_one]
  apply ENNReal.ofReal_le_ofReal
  have hnR : (0 : ℝ) ≤ (↑(k + 1) : ℝ) := by positivity
  calc
    _ ≤ (2 * K) ^ (k + 1) := by
      rw [mul_pow, mul_comm (2 ^ (k + 1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_succ k)) (by positivity)
    _ ≤ Real.exp (2 * K * (↑(k + 1) : ℝ)) := by
      rw [mul_comm _ (↑(k + 1) : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * K)]) _
    _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right
      (mul_nonneg (by positivity) hnR) (by linarith))

end KPZ.Partition
