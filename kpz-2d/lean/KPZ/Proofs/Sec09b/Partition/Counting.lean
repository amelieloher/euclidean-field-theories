module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Ring

/-!
# Weighted counting for a partition

The sum over prescribed marks in Step 1 of the proof of Lemma 9.19.
-/

open scoped ENNReal
open MeasureTheory

namespace KPZ.Partition

/-- A list of mark choices, including the choice of no mark at each time. -/
private abbrev Choices (L : Type*) (n : ℕ) := Fin n → Option (L × L)

private noncomputable def choiceTerm {L : Type*} (w : L → L → ℝ≥0∞) :
    (n : ℕ) → (Fin n → L → L → ℝ≥0∞) → L → Choices L n → ℝ≥0∞
  | 0, _, _, _ => 1
  | n + 1, m, x, a =>
    match a 0 with
    | none => choiceTerm w n (fun i => m i.succ) x (fun i => a i.succ)
    | some (y, z) => w x y * w y z * m 0 y z *
        choiceTerm w n (fun i => m i.succ) z (fun i => a i.succ)

private noncomputable def totalWeight {L : Type*} (w : L → L → ℝ≥0∞) (n : ℕ)
    (m : Fin n → L → L → ℝ≥0∞) (x : L) :=
  ∑' a : Choices L n, choiceTerm w n m x a

private theorem tsum_fin_succ_option {L : Type*} {n : ℕ} (f : Choices L (n + 1) → ℝ≥0∞) :
    ∑' a, f a = (∑' a : Choices L n, f (Fin.cons none a)) +
      ∑' p : L × L, ∑' a : Choices L n, f (Fin.cons (some p) a) := by
  let e : Choices L (n + 1) ≃ Option (L × L) × Choices L n :=
    ⟨fun a => (a 0, fun j => a j.succ), fun p => Fin.cons p.1 p.2,
      fun a => by ext j; exact Fin.cases (by rfl) (fun _ => by rfl) j,
      fun p => by simp⟩
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  rw [← (Equiv.optionEquivSumPUnit.{0} (L × L)).symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable]
  simp [e, add_comm]

private theorem totalWeight_zero {L : Type*} (w : L → L → ℝ≥0∞) (m) (x : L) :
    totalWeight w 0 m x = 1 := by
  simp [totalWeight, choiceTerm, tsum_fintype]

private theorem totalWeight_succ {L : Type*} (w : L → L → ℝ≥0∞) (n : ℕ) (m) (x : L) :
    totalWeight w (n + 1) m x = totalWeight w n (fun j => m j.succ) x +
      ∑' p : L × L, w x p.1 * w p.1 p.2 * m 0 p.1 p.2 *
        totalWeight w n (fun j => m j.succ) p.2 := by
  unfold totalWeight
  rw [tsum_fin_succ_option]
  simp only [choiceTerm, Fin.cons_zero, Fin.cons_succ, ← ENNReal.tsum_mul_left]

private theorem totalWeight_const {L : Type*} (w : L → L → ℝ≥0∞) {W : ℝ≥0∞}
    (hw : ∀ x, ∑' y, w x y = W) (p : ℝ≥0∞) (n : ℕ) (x : L) :
    totalWeight w n (fun _ _ _ => p) x = (1 + W ^ 2 * p) ^ n := by
  induction n generalizing x with
  | zero => rw [totalWeight_zero, pow_zero]
  | succ n ih =>
    rw [totalWeight_succ, ih, ENNReal.tsum_prod']
    simp_rw [ih]
    have hsum (y : L) : (∑' z, w x y * w y z * p * (1 + W ^ 2 * p) ^ n) =
        w x y * W * p * (1 + W ^ 2 * p) ^ n := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hw]
    simp_rw [hsum]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hw,
      pow_succ']
    ring

private theorem pathWeight_le {L : Type*} (w : L → L → ℝ≥0∞)
    (hw : ∀ a b c, w a b * w b c ≤ w a c) (hw₁ : ∀ a b, w a b ≤ 1)
    (hw₂ : ∀ a, w a a = 1) (n : ℕ)
    (m : Fin n → L → L → ℝ≥0∞) (x : L) (y : Fin (n + 1) → L) :
    w x (y 0) * (∏ j : Fin n, w (y j.castSucc) (y j.succ) *
      (1 + m j (y j.castSucc) (y j.succ))) ≤ totalWeight w n m x := by
  induction n generalizing x with
  | zero =>
    rw [totalWeight_zero, Finset.univ_eq_empty, Finset.prod_empty]
    simpa only [mul_one] using hw₁ x (y 0)
  | succ n ih =>
    rw [totalWeight_succ, Fin.prod_univ_succ]
    let a := y 0
    let b := y (Fin.succ 0)
    let T := ∏ j : Fin n, w (y j.succ.castSucc) (y j.succ.succ) *
      (1 + m j.succ (y j.succ.castSucc) (y j.succ.succ))
    let M := m 0 a b
    change w x a * (w a b * (1 + M) * T) ≤ _
    have ht (z : L) : w z b * T ≤ totalWeight w n (fun j => m j.succ) z := by
      simpa only [T, b, Fin.succ_castSucc] using ih (fun j => m j.succ) z (fun j => y j.succ)
    calc
      _ = w x a * w a b * T + w x a * w a b * M * T := by ring
      _ ≤ totalWeight w n (fun j => m j.succ) x +
          w x a * w a b * M * totalWeight w n (fun j => m j.succ) b := by
        gcongr
        · exact (mul_le_mul_of_nonneg_right (hw x a b) (zero_le : 0 ≤ T)).trans (ht x)
        · exact (show T ≤ _ by simpa only [hw₂, one_mul] using ht b)
      _ ≤ _ := add_le_add_right (ENNReal.le_tsum (f := fun p : L × L =>
        w x p.1 * w p.1 p.2 * m 0 p.1 p.2 * totalWeight w n (fun j => m j.succ) p.2) (a,b)) _

private theorem choiceTerm_factor {L : Type*} (w : L → L → ℝ≥0∞) (n : ℕ)
    (m : Fin n → L → L → ℝ≥0∞) (x : L) (a : Choices L n) :
    choiceTerm w n m x a = choiceTerm w n (fun _ _ _ => 1) x a *
      ∏ j : Fin n, (a j).elim 1 (fun p => m j p.1 p.2) := by
  induction n generalizing x with
  | zero => simp [choiceTerm]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    cases h : a 0 with
    | none =>
      simpa only [choiceTerm, h, Option.elim, one_mul] using
        (ih (fun j => m j.succ) x (fun j => a j.succ))
    | some p =>
      obtain ⟨y, z⟩ := p
      simp only [choiceTerm, h, Option.elim, mul_one]
      rw [ih (fun j => m j.succ) z (fun j => a j.succ)]
      simp only [Option.elim]
      ring

private theorem product_mark_indicator {L Ω : Type*} {n : ℕ}
    (E : Fin n → Option (L × L) → Set Ω) (hE : ∀ j, E j none = Set.univ)
    (a : Choices L n) (ω : Ω) :
    (∏ j : Fin n, (a j).elim 1 (fun p => (E j (some p)).indicator
      (fun _ => (1 : ℝ≥0∞)) ω)) =
      (⋂ j, E j (a j)).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  by_cases h : ω ∈ ⋂ j, E j (a j)
  · rw [Set.indicator_of_mem h]
    refine Finset.prod_eq_one fun j _ => ?_
    have hj := Set.mem_iInter.mp h j
    cases ha : a j with
    | none => rfl
    | some p => exact Set.indicator_of_mem (ha ▸ hj) (fun _ => (1 : ℝ≥0∞))
  · rw [Set.indicator_of_notMem h]
    obtain ⟨j, hj⟩ : ∃ j, ω ∉ E j (a j) := by simpa only [Set.mem_iInter, not_forall] using h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    cases ha : a j with
    | none => exact (hj (by simp only [ha, hE, Set.mem_univ])).elim
    | some p => exact Set.indicator_of_notMem (ha ▸ hj) (fun _ => (1 : ℝ≥0∞))

/-- Weighted count of high intervals, before Jensen's inequality. -/
public theorem lintegral_partition_weight {L Ω : Type*} [Countable L] [MeasurableSpace Ω]
    (μ : Measure Ω) {w : L → L → ℝ≥0∞} {W : ℝ≥0∞} (hw : ∀ x, ∑' y, w x y = W)
    (htri : ∀ a b c, w a b * w b c ≤ w a c) (hle : ∀ a b, w a b ≤ 1)
    (hdiag : ∀ a, w a a = 1) {n : ℕ}
    (E : Fin n → Option (L × L) → Set Ω) (hE : ∀ j, E j none = Set.univ)
    (hm : ∀ j u, MeasurableSet (E j u)) (p : ℝ≥0∞)
    (hprob : ∀ a : Fin n → Option (L × L), μ (⋂ j, E j (a j)) ≤
      ∏ j : Fin n, (a j).elim 1 (fun _ => p))
    (x : L) (y : Ω → Fin (n + 1) → L) :
    (∫⁻ ω, w x (y ω 0) * (∏ j : Fin n, w (y ω j.castSucc) (y ω j.succ) *
      (1 + (E j (some (y ω j.castSucc, y ω j.succ))).indicator (fun _ => 1) ω)) ∂μ) ≤
      (1 + W ^ 2 * p) ^ n := by
  classical
  let m (ω : Ω) (j : Fin n) (a b : L) := (E j (some (a, b))).indicator
    (fun _ => (1 : ℝ≥0∞)) ω
  refine (lintegral_mono fun ω => pathWeight_le w htri hle hdiag n (m ω) x (y ω)).trans ?_
  have hterm (a : Choices L n) (ω : Ω) :
      choiceTerm w n (m ω) x a = choiceTerm w n (fun _ _ _ => 1) x a *
        (⋂ j, E j (a j)).indicator (fun _ => 1) ω := by
    rw [choiceTerm_factor, ← product_mark_indicator E hE]
  have hmeas (a : Choices L n) : Measurable (fun ω => choiceTerm w n (m ω) x a) := by
    simp_rw [hterm]
    exact measurable_const.mul (measurable_const.indicator (MeasurableSet.iInter fun j => hm j _))
  simp only [totalWeight, lintegral_tsum (fun a => (hmeas a).aemeasurable)]
  rw [← totalWeight_const w hw p n x]
  apply ENNReal.tsum_le_tsum
  intro a
  change _ ≤ choiceTerm w n (fun _ _ _ => p) x a
  simp_rw [hterm]
  rw [lintegral_const_mul _ (measurable_const.indicator (MeasurableSet.iInter fun j => hm j _)),
    lintegral_indicator_const (MeasurableSet.iInter fun j => hm j _), one_mul, choiceTerm_factor w n (fun _ _ _ => p) x a]
  exact mul_le_mul_of_nonneg_left (hprob a) (zero_le)

end KPZ.Partition
