module

public import KPZ.Proofs.Sec06.Expansion.Polynomial
import KPZ.Proofs.Sec06.Expansion.FreeTransfers
import KPZ.Proofs.Sec06.Expansion.FreeInvariants
import KPZ.Proofs.Sec06.Expansion.Terminal
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.Contraction

/-! Block decomposition of the interval polynomial and the weighted contraction
for uninterrupted blocks of free transfers, Step 2 of the proof of Theorem 6.4. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

/-- Composition of the degree-zero maps on consecutive intervals. -/
@[expose] public noncomputable def freeChain
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (i m : ℕ) : ℕ → PositionMeasures m →ₗ[ℝ] PositionMeasures m
  | 0 => LinearMap.id
  | L + 1 => (F i m 0).comp (freeChain F (i + 1) m L)

/-- The positive-degree portion of an interval step. -/
@[expose] public noncomputable def positiveIntervalCoefficient
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (m : ℕ) → PositionMeasures m) (i L m j : ℕ) : PositionMeasures m :=
  ∑ a ∈ Finset.range j, F i m (a + 1)
    (intervalCoefficient F B (i + 1) L (m + 2 * (a + 1)) (j - (a + 1)))

/-- Group the terms by the earliest interval that contributes positive degree. -/
public theorem intervalCoefficient_firstInsertion
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (B : (m : ℕ) → PositionMeasures m) (i L m j : ℕ) :
    intervalCoefficient F B i L m j =
      (freeChain F i m L) (if j = 0 then B m else 0) +
        ∑ b ∈ Finset.range L, freeChain F i m b
          (positiveIntervalCoefficient F B (i + b) (L - (b + 1)) m j) := by
  induction L generalizing i with
  | zero =>
    simp only [intervalCoefficient, freeChain, LinearMap.id_apply, Finset.range_zero,
      Finset.sum_empty, add_zero]
  | succ L ih =>
    rw [intervalCoefficient, Finset.sum_range_succ', freeChain, Finset.sum_range_succ',
      Nat.sub_zero]
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [ih (i + 1), LinearMap.comp_apply, map_add, map_sum]
    simp only [freeChain, LinearMap.comp_apply, Nat.add_sub_add_right,
      LinearMap.id_apply, Nat.add_sub_cancel]
    have he :
        (∑ b ∈ Finset.range L, (F i m 0) ((freeChain F (i + 1) m b)
          (positiveIntervalCoefficient F B (i + (b + 1)) (L - (b + 1)) m j))) =
        ∑ b ∈ Finset.range L, (F i m 0) ((freeChain F (i + 1) m b)
          (positiveIntervalCoefficient F B (i + 1 + b) (L - (b + 1)) m j)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [show i + (b + 1) = i + 1 + b by omega]
    rw [he]
    unfold positiveIntervalCoefficient
    abel

private theorem schedule_step_mono {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    smoothingSchedule l T i ≤ smoothingSchedule l T (i + 1) := by
  rw [smoothingSchedule]
  exact le_add_of_nonneg_right (le_min
    (zero_le_one.trans (terminalSchedule_bounds hl hlt hT i).1) (sq_nonneg _))

/-- The measure obtained by a free block is the direct free backward transfer. -/
public theorem freeChain_transfer
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1)
    {N n : ℕ}
    (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m)
    (hF : ∀ i m, i < N → m ≤ n → ∀ ν : PositionMeasures m, IsProjectedMeasure l ν →
      IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T (i + 1)) ν (F i m 0 ν))
    {m : ℕ} (hm : m ≤ n) {ν : PositionMeasures m} (hν : IsProjectedMeasure l ν)
    (i L : ℕ) (hL : i + L ≤ N) :
    IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T (i + L)) ν
      (freeChain F i m L ν) := by
  induction L generalizing i with
  | zero =>
    refine ⟨hν, fun f _ _ _ => ?_⟩
    simp only [freeChain, LinearMap.id_apply, Nat.add_zero]
    congr 1
    funext X
    rw [freeTransfer, ite_eq_right (lt_irrefl _)]
  | succ L ih =>
    have h := ih (i + 1) (by omega)
    rw [show i + L.succ = i + 1 + L by omega, freeChain, LinearMap.comp_apply]
    apply freeTransfer_comp hl
      (zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT i).1)
      (schedule_step_mono hl hlt hT i) _ h
      (hF i m (by omega) hm _ h.1)
    apply monotone_nat_of_le_succ (schedule_step_mono hl hlt hT)
    omega

private theorem emptyPositionMeasure_eq_zero (ν : PositionMeasures 0) (hν : ν Set.univ = 0) :
    ν = 0 := by
  ext S hS
  by_cases h : S.Nonempty
  · have he : S = Set.univ := Set.eq_univ_of_forall fun X => by
      obtain ⟨Y,hY⟩ := h
      exact (Subsingleton.elim Y X) ▸ hY
    rw [he, hν, zero_apply]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, ν.empty, zero_apply]

/-- Every uninterrupted free block contracts on projected mass-zero measures.
The zero-coordinate case has only the zero mass-zero measure. -/
public theorem freeChain_mix :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {T : ℝ}, T ∈ Set.Icc (0 : ℝ) 1 → ∀ N : ℕ,
    ∀ (F : ℕ → (m a : ℕ) → PositionMeasures (m + 2 * a) →ₗ[ℝ] PositionMeasures m),
    (∀ i m, i < N → m ≤ n → ∀ ν : PositionMeasures m, IsProjectedMeasure l ν →
      IsFreeTransfer l (smoothingSchedule l T i) (smoothingSchedule l T (i + 1)) ν (F i m 0 ν)) →
    ∀ i L m, i + L ≤ N → m ≤ n → ∀ ν : PositionMeasures m, IsProjectedMeasure l ν →
      ν Set.univ = 0 →
      weightedVariation (scheduleWeight l T i) (freeChain F i m L ν) ≤
        ENNReal.ofReal (C * Real.exp (-c * L)) *
          weightedVariation (scheduleWeight l T (i + L)) ν := by
  obtain ⟨c,hc,h⟩ := weightedFreeTransferContraction
  classical
  have hex (m : ℕ) (hm : 1 ≤ m) := h m hm
  let C₀ (m : ℕ) : ℝ := if hm : 1 ≤ m then Classical.choose (hex m hm) else 0
  have hnon (m : ℕ) : 0 ≤ C₀ m := by
    by_cases hm : 1 ≤ m
    · simpa only [C₀, dite_eq_left hm] using (Classical.choose_spec (hex m hm)).1.le
    · simp only [C₀, dite_eq_right hm, le_refl]
  refine ⟨c,hc,fun n => ⟨1 + ∑ m ∈ Finset.range (n + 1), C₀ m, ?_, ?_⟩⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => hnon m)
  intro l hl hlt T hT N F hF i L m hL hm ν hν hmass
  by_cases hm₀ : m = 0
  · subst m
    rw [emptyPositionMeasure_eq_zero ν hmass, map_zero, weightedVariation_zero]
    exact bot_le
  have hm₁ : 1 ≤ m := by omega
  obtain ⟨ρ, hρ, _, hmix⟩ := (Classical.choose_spec (hex m hm₁)).2 l hl hlt T hT i (i + L) (by omega) ν hν
  rw [freeTransfer_unique hl hlt (freeChain_transfer hl hlt hT F hF hm hν i L hL) hρ]
  have hbound : C₀ m ≤ 1 + ∑ p ∈ Finset.range (n + 1), C₀ p :=
    (Finset.single_le_sum (f := C₀) (fun p _ => hnon p) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hh := hmix hmass
  rw [← show C₀ m = Classical.choose (hex m hm₁) by simp only [C₀, dite_eq_left hm₁]] at hh
  apply hh.trans
  push_cast
  rw [add_sub_cancel_left]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le))
    le_rfl

end KPZ.Expansion
