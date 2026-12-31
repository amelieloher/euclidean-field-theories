module

public import KPZ.Proofs.Sec06.Expansion.FreeChain
import KPZ.Proofs.Sec06.Expansion.FreeInvariants
import KPZ.Proofs.Sec06.Expansion.Terminal
import KPZ.Proofs.Sec06.Expansion.Variation

/-! The terminal replacement error in Step 2 of the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

private theorem symmetric_zero (n : ℕ) : IsSymmetricPositions (0 : PositionMeasures n) :=
  fun _ => VectorMeasure.map_zero _

private theorem symmetric_sum {ι : Type*} {n : ℕ} (S : Finset ι) (V : ι → PositionMeasures n)
    (hV : ∀ i ∈ S, IsSymmetricPositions (V i)) : IsSymmetricPositions (∑ i ∈ S, V i) := by
  intro σ
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using symmetric_zero n σ
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, VectorMeasure.map_add, hV j (Finset.mem_insert_self _ _) σ,
      ih (fun i hi => hV i (Finset.mem_insert_of_mem hi))]

private theorem mass_sum {ι : Type*} {n : ℕ} (S : Finset ι) (V : ι → PositionMeasures n)
    (hV : ∀ i ∈ S, V i Set.univ = 0) : (∑ i ∈ S, V i) Set.univ = 0 := by
  let ev : PositionMeasures n →+ ℝ :=
    { toFun := fun ν => ν Set.univ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (∑ i ∈ S, V i) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero hV

private theorem four_mul_exp_eq {c C H M x : ℝ} {L b : ℕ} (hb : b + 1 ≤ L) :
    (C * Real.exp (-c * b)) * M * (x * C * H * Real.exp (-c * (L - (b + 1) : ℕ))) =
      (x * (C * M * Real.exp c)) * (C * H * Real.exp (-c * L)) := by
  have he : Real.exp (-c * b) * Real.exp (-c * (L - (b + 1) : ℕ)) =
      Real.exp c * Real.exp (-c * L) := by
    rw [← Real.exp_add, ← Real.exp_add, Nat.cast_sub hb, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  calc
    _ = (x*C*H*C*M) * (Real.exp (-c * b) * Real.exp (-c * (L - (b + 1) : ℕ))) := by ring
    _ = _ := by rw [he]; ring

/-- At fixed degree, only a bounded number of positive-degree maps interrupt
the contracted free blocks. The degree bound includes the choice of those blocks. -/
public theorem interval_replacement
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1)
    {N n K : ℕ} {c C H M : ℝ} (hC : 1 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (m : ℕ) → PositionMeasures m)
    (hB : ∀ m ≤ n, IsProjectedMeasure l (B m) ∧ IsSymmetricPositions (B m) ∧
      B m Set.univ = 0 ∧ weightedVariation (scheduleWeight l T N) (B m) ≤ ENNReal.ofReal H)
    (hF : ∀ i m, i < N → m ≤ n → ∀ ν : PositionMeasures m, IsProjectedMeasure l ν →
      IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T (i + 1)) ν (F i m 0 ν))
    (hP : ∀ i m a, i < N → m + 2 * a ≤ n → 0 < a → a ≤ K →
      ∀ ν : PositionMeasures (m + 2 * a), IsProjectedMeasure l ν → IsSymmetricPositions ν →
        IsProjectedMeasure l (F i m a ν) ∧ IsSymmetricPositions (F i m a ν) ∧
        F i m a ν Set.univ = 0 ∧
        weightedVariation (scheduleWeight l T i) (F i m a ν) ≤
          ENNReal.ofReal M * weightedVariation (scheduleWeight l T (i + 1)) ν)
    (hmix : ∀ i L m, i + L ≤ N → m ≤ n → ∀ ν : PositionMeasures m, IsProjectedMeasure l ν →
      ν Set.univ = 0 → weightedVariation (scheduleWeight l T i) (freeChain F i m L ν) ≤
        ENNReal.ofReal (C * Real.exp (-c * L)) *
          weightedVariation (scheduleWeight l T (i + L)) ν) :
    ∀ j ≤ K, ∀ i L m, i + L = N → m + 2 * j ≤ n →
      let S : ℝ := (1 + N) * (1 + K * (C * M * Real.exp c))
      let Q := intervalCoefficient F B i L m j
      IsProjectedMeasure l Q ∧ IsSymmetricPositions Q ∧ Q Set.univ = 0 ∧
      weightedVariation (scheduleWeight l T i) Q ≤
        ENNReal.ofReal (S ^ j * C * H * Real.exp (-c * L)) := by
  let D := C * M * Real.exp c
  let S : ℝ := (1 + N) * (1 + K * D)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hD : 0 ≤ D := by positivity
  have hS : 1 ≤ S := by
    apply one_le_mul_of_one_le_of_one_le <;> exact le_add_of_nonneg_right (by positivity)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj i L m hi hm
    dsimp only
    rw [intervalCoefficient_firstInsertion]
    by_cases hj₀ : j = 0
    · subst j
      have hm' : m ≤ n := by omega
      obtain ⟨hp,hs,hz,hb⟩ := hB m hm'
      have h := freeChain_transfer hl hlt hT F hF hm' hp i L hi.le
      simp only [ite_true, positiveIntervalCoefficient, Finset.range_zero, Finset.sum_empty,
        map_zero, Finset.sum_const_zero, add_zero, pow_zero, one_mul]
      have hmass := (freeTransfer_mass hl hlt
        (zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT i).1) h).trans hz
      have him := hmix i L m hi.le hm' (B m) hp hz
      refine ⟨h.1, freeTransfer_symmetric hl hlt
        (zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT i).1)
        (monotone_nat_of_le_succ (fun t => by
          rw [smoothingSchedule]
          exact le_add_of_nonneg_right (le_min
            (zero_le_one.trans (terminalSchedule_bounds hl hlt hT t).1) (sq_nonneg _)))
          (Nat.le_add_right i L)) h hs, hmass, him.trans ?_⟩
      rw [hi]
      refine (mul_le_mul' le_rfl hb).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp only [ite_eq_right hj₀, map_zero, zero_add, positiveIntervalCoefficient, map_sum]
    let V (b a : ℕ) := freeChain F i m b
      (F (i + b) m (a + 1)
        (intervalCoefficient F B (i + b + 1) (L - (b + 1)) (m + 2 * (a + 1)) (j - (a + 1))))
    let E := C * H * Real.exp (-c * L)
    have hE : 0 ≤ E := by positivity
    have hterm (b a : ℕ) (hb : b ∈ Finset.range L) (ha : a ∈ Finset.range j) :
        IsProjectedMeasure l (V b a) ∧ IsSymmetricPositions (V b a) ∧ V b a Set.univ = 0 ∧
        weightedVariation (scheduleWeight l T i) (V b a) ≤ ENNReal.ofReal (S ^ (j - 1) * D * E) := by
      have hb' := Finset.mem_range.mp hb
      have ha' := Finset.mem_range.mp ha
      let U := intervalCoefficient F B (i + b + 1) (L - (b + 1)) (m + 2 * (a + 1)) (j - (a + 1))
      have hU := ih (j - (a + 1)) (by omega) (by omega) (i + b + 1) (L - (b + 1))
        (m + 2 * (a + 1)) (by omega) (by omega)
      obtain ⟨hp,hs,hz,hweight⟩ := hP (i + b) m (a + 1) (by omega)
        (by omega) (by omega) (by omega) U hU.1 hU.2.1
      have h := freeChain_transfer hl hlt hT F hF (show m ≤ n by omega) hp i b (by omega)
      have hr : 0 < smoothingSchedule l T i :=
        zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT i).1
      refine ⟨h.1, freeTransfer_symmetric hl hlt hr ?_ h hs,
        (freeTransfer_mass hl hlt hr h).trans hz, ?_⟩
      · apply monotone_nat_of_le_succ (fun t => by
          rw [smoothingSchedule]
          exact le_add_of_nonneg_right (le_min
            (zero_le_one.trans (terminalSchedule_bounds hl hlt hT t).1) (sq_nonneg _)))
        omega
      have him := hmix i b m (by omega) (by omega) _ hp hz
      refine him.trans ((mul_le_mul' le_rfl (hweight.trans
        (mul_le_mul' le_rfl hU.2.2.2))).trans ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change (C * Real.exp (-c * b)) * M *
        (S ^ (j - (a + 1)) * C * H * Real.exp (-c * (L - (b + 1) : ℕ))) ≤ _
      rw [four_mul_exp_eq (show b + 1 ≤ L by omega)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hS (by omega)) hD) hE
    let V' (b : ℕ) := ∑ a ∈ Finset.range j, V b a
    change IsProjectedMeasure l (∑ b ∈ Finset.range L, V' b) ∧
      IsSymmetricPositions (∑ b ∈ Finset.range L, V' b) ∧
      (∑ b ∈ Finset.range L, V' b) Set.univ = 0 ∧
      weightedVariation (scheduleWeight l T i) (∑ b ∈ Finset.range L, V' b) ≤ _
    refine ⟨projected_sum _ _ (fun b hb => projected_sum _ _ fun a ha => (hterm b a hb ha).1),
      symmetric_sum _ _ (fun b hb => symmetric_sum _ _ fun a ha => (hterm b a hb ha).2.1),
      mass_sum _ _ (fun b hb => mass_sum _ _ fun a ha => (hterm b a hb ha).2.2.1), ?_⟩
    refine (weightedVariation_sum _ _ _).trans ?_
    have hsum : (∑ b ∈ Finset.range L, weightedVariation (scheduleWeight l T i) (V' b)) ≤
        ∑ _ ∈ Finset.range L, ∑ _ ∈ Finset.range j, ENNReal.ofReal (S ^ (j - 1) * D * E) :=
      Finset.sum_le_sum fun b hb => (weightedVariation_sum _ _ _).trans
        (Finset.sum_le_sum fun a ha => (hterm b a hb ha).2.2.2)
    apply hsum.trans
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg j), ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
    apply ENNReal.ofReal_le_ofReal
    have hLj : (L : ℝ) * (j : ℝ) * D ≤ S := by
      have hLN : (L : ℝ) ≤ 1 + N := by exact_mod_cast (show L ≤ 1 + N by omega)
      have hJK : (j : ℝ) * D ≤ 1 + K * D :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hD).trans
          (le_add_of_nonneg_left zero_le_one)
      rw [mul_assoc]
      exact mul_le_mul hLN hJK (by positivity) (by positivity)
    calc
      _ = S ^ (j - 1) * ((L : ℝ) * (j : ℝ) * D) * E := by ring
      _ ≤ S ^ (j - 1) * S * E := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLj (pow_nonneg (zero_le_one.trans hS) _)) hE
      _ = _ := by
        rw [← pow_succ, show j - 1 + 1 = j by omega]
        dsimp only [E, S, D]
        ring

end KPZ.Expansion
