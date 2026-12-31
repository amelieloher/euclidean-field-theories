module

public import SigmaModel.Proofs.FieldLimit.Sobolev.TimeMoments

/-! Uniform time supremum estimate for the spin cell tests (L8282–L8287). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldSobolev

private theorem log_scale (l : ℕ) :
    (1 + Real.log ((2 : ℝ) ^ l)) ^ (3 / 2 : ℝ) ≤ ((l : ℝ) + 1) ^ 2 := by
  rw [Real.log_pow]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hbase : 1 ≤ 1 + (l : ℝ) * Real.log 2 := le_add_of_nonneg_right (by positivity)
  have hbase' : 1 + (l : ℝ) * Real.log 2 ≤ (l : ℝ) + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) l)]
  calc
    _ ≤ (1 + (l : ℝ) * Real.log 2) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (zero_le_one.trans hbase) hbase' 2

private theorem square_le_geometric (l : ℕ) :
    ((l : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    by_cases hl : l ≤ 1
    · interval_cases l <;> norm_num
    · rw [Nat.cast_succ]
      have hl' : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
      have hh : ((l : ℝ) + 1 + 1) ^ 2 ≤ 2 * ((l : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg ((l : ℝ) - 2)]
      calc
        _ ≤ 2 * ((l : ℝ) + 1) ^ 2 := hh
        _ ≤ 2 * (4 * (2 : ℝ) ^ l) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring

/-- A quarter-Hölder estimate restricted to time differences at most one suffices. -/
theorem spin_cell_sup (p T Cᵥ Cᵢ : ℝ) (hp : 8 ≤ p) (hT : 0 < T)
    (hv : 0 < Cᵥ) (hi : 0 < Cᵢ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
      [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
      (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → C(Icc 0 T, H)),
      AEMeasurable Y P → ∀ l : ℕ,
      (∀ t, eLpNorm (fun o => Y o t) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cᵥ * (1 + Real.log ((2 : ℝ) ^ l)) ^ (3 / 2 : ℝ))) →
      (∀ s t, dist s t ≤ 1 → eLpNorm (fun o => Y o t - Y o s) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cᵢ * (2 : ℝ) ^ l * (dist s t) ^ (1 / 4 : ℝ))) →
      eLpNorm Y 2 P ≤ ENNReal.ofReal
        (M * ((2 : ℝ) ^ (8 / p)) ^ l * ((l : ℝ) + 1) ^ 2) := by
  let B := 8 * Cᵥ + Cᵢ
  have hB : 0 < B := by positivity
  obtain ⟨M, hM, H⟩ := cell_path_sup p T B hp hT hB
  refine ⟨M, hM, ?_⟩
  intro Ω H' _ _ _ _ _ P _ Y hY l hval hinc
  have hval' (t : Icc 0 T) : eLpNorm (fun o => Y o t) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Cᵥ * ((l : ℝ) + 1) ^ 2) :=
    (hval t).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (log_scale l) hv.le))
  apply H P Y hY l
  · intro t
    refine (hval' t).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
  · intro s t
    by_cases hd : dist s t ≤ 1
    · refine (hinc s t hd).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      dsimp [B]
      linarith
    · have hp₁ : 1 ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc
        _ ≤ eLpNorm (fun o => Y o t) (ENNReal.ofReal p) P +
            eLpNorm (fun o => Y o s) (ENNReal.ofReal p) P := eLpNorm_sub_le hp₁
        _ ≤ ENNReal.ofReal (Cᵥ * ((l : ℝ) + 1) ^ 2) +
            ENNReal.ofReal (Cᵥ * ((l : ℝ) + 1) ^ 2) := add_le_add (hval' _) (hval' _)
        _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h₁ : Cᵥ * ((l : ℝ) + 1) ^ 2 ≤ Cᵥ * (4 * (2 : ℝ) ^ l) :=
            mul_le_mul_of_nonneg_left (square_le_geometric l) hv.le
          have h₂ : 1 ≤ (dist s t) ^ (1 / 4 : ℝ) :=
            Real.one_le_rpow (le_of_not_ge hd) (by norm_num)
          calc
            _ ≤ (8 * Cᵥ) * (2 : ℝ) ^ l := by linarith
            _ ≤ B * (2 : ℝ) ^ l * (dist s t) ^ (1 / 4 : ℝ) := by
              calc
                _ ≤ B * (2 : ℝ) ^ l := by dsimp [B]; gcongr; linarith
                _ ≤ _ := le_mul_of_one_le_right (by positivity) h₂

end SigmaModel.FieldSobolev
