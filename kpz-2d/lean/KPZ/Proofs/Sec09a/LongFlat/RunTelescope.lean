module

public import KPZ.Proofs.Sec09a.LongFlat.LevelNeighbour
public import KPZ.Proofs.Sec09a.LongFlat.FinestInformation
import Mathlib.Tactic.Linarith

/-!
# Summing short-run mesh residuals

Extension to the common run and summation over the two parities,
Step 6 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

private theorem average_short_le {N u : ℕ} (hN : 64 ≤ N) (hu : 16 * u ≤ N)
    (f : ℕ → ℝ≥0∞) :
    ennRunAverage (centralStart N + u) (shortLength N) f ≤
      3 * ennRunAverage (centralStart N) (centralLength N) f := by
  let n := shortLength N
  let m := centralLength N
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (shortLength_pos hN)
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by
    have := (centralForecastRun N hN).2.1
    omega)
  have hlen : (m : ℝ) ≤ 3 * n := by exact_mod_cast centralLength_le_short hN
  have hinv : (n : ℝ)⁻¹ ≤ 3 * (m : ℝ)⁻¹ := by
    rw [← one_div, ← one_div, ← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ hn hm).2 (by linarith)
  have hcast := ENNReal.ofReal_le_ofReal hinv
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_inv_of_pos hm,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat] at hcast
  unfold ennRunAverage
  rw [← mul_assoc]
  exact mul_le_mul' hcast (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hk => shortRun_shift_subset hu hk) (fun _ _ _ => bot_le))

private theorem sum_runAverage (S : Finset ℕ) (a n : ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    ∑ j ∈ S, ennRunAverage a n (f j) = ennRunAverage a n (fun k => ∑ j ∈ S, f j k) := by
  simp only [ennRunAverage, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Summing the possibly shifted short averages costs at most six times the average information
at the observation mesh. -/
theorem sumShortResiduals {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (Q : Measure (Ω × Path)) [IsProbabilityMeasure Q]
    (N : ℕ) (hN : 64 ≤ N) (S : Finset ℕ) (u : ℕ → ℕ) (fine coarse : ℕ → ℤ)
    (i₀ : ℤ) (past : Bool) (hu : ∀ j ∈ S, 16 * u j ≤ N)
    (hmesh : ∀ j ∈ S, i₀ ≤ fine j ∧ fine j ≤ coarse j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i + 2 ≤ j → coarse i ≤ fine j) :
    ∑ j ∈ S, ennRunAverage (centralStart N + u j) (shortLength N)
      (sideMeshResidual Q ξ N past (fine j) (coarse j)) ≤
      6 * ennRunAverage (centralStart N) (centralLength N) (fun k =>
        condMutualInfo Q (cutIndex k i₀)
          (pathNoiseSigma ξ (timeSlab (sideStart k past) (sideEnd N k past))) ⊥) := by
  let F (k : ℕ) := condMutualInfo Q (cutIndex k i₀)
    (pathNoiseSigma ξ (timeSlab (sideStart k past) (sideEnd N k past))) ⊥
  let G (j : ℕ) := sideMeshResidual Q ξ N past (fine j) (coarse j)
  calc
    _ ≤ ∑ j ∈ S, 3 * ennRunAverage (centralStart N) (centralLength N) (G j) :=
      Finset.sum_le_sum fun j hj => average_short_le hN (hu j hj) (G j)
    _ = 3 * ennRunAverage (centralStart N) (centralLength N) (fun k => ∑ j ∈ S, G j k) := by
      rw [← Finset.mul_sum, sum_runAverage]
    _ ≤ 3 * ennRunAverage (centralStart N) (centralLength N) (fun k => 2 * F k) :=
      mul_le_mul' le_rfl (ennRunAverage_mono fun k _ =>
        sumMeshResidual Q (pathNoise_le hξ _) k i₀ fine coarse S hmesh hd)
    _ = _ := by
      change 3 * ennRunAverage (centralStart N) (centralLength N) (fun k => 2 * F k) =
        6 * ennRunAverage (centralStart N) (centralLength N) F
      unfold ennRunAverage
      rw [← Finset.mul_sum, ← show (3 : ℝ≥0∞) * 2 = 6 by norm_num]
      ac_rfl

end KPZ.LongFlat
