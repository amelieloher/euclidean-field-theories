module

public import SigmaModel.Statements.Pin.Primitive
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Labelwise moments and bounded free prediction products for L4661–L4666. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinPreliminary

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ}

/-- Finiteness of a maximum over finitely many finite moments. -/
theorem sup_ne_top {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {f : I → Ω → E} (hf : ∀ x, MemLp (f x) (ENNReal.ofReal p) μ) :
    pinSup μ p f ≠ ⊤ := by
  unfold pinSup
  exact ne_of_lt (Finset.sup_lt_iff (by simp) |>.mpr fun x _ => (hf x).eLpNorm_lt_top)

/-- The squared moment is the moment of the squared norm at half the exponent. -/
theorem square_norm {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hp : 0 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (fun q => ‖f q‖ ^ 2) (ENNReal.ofReal (p / 2)) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ 2 := by
  have h := eLpNorm_norm_rpow (p := ENNReal.ofReal (p / 2)) f
    hf.aestronglyMeasurable (show (0 : ℝ) < 2 by norm_num)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p / 2),
    show p / 2 * 2 = p by ring] at h
  simpa only [Real.rpow_two, ENNReal.rpow_two] using h

/-- Squaring a finite maximum of moments commutes with the maximum. -/
theorem sup_square {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {f : I → Ω → E} (hp : 0 ≤ p) (hf : ∀ x, MemLp (f x) (ENNReal.ofReal p) μ) :
    pinSup μ (p / 2) (fun x q => ‖f x q‖ ^ 2) = (pinSup μ p f) ^ 2 := by
  classical
  unfold pinSup
  simp_rw [square_norm hp (hf _)]
  apply le_antisymm
  · exact Finset.sup_le fun x hx => ENNReal.pow_le_pow_left (Finset.le_sup (f := fun x =>
      eLpNorm (f x) (ENNReal.ofReal p) μ) hx)
  · let F := fun x : I => eLpNorm (f x) (ENNReal.ofReal p) μ
    change (Finset.univ.sup F) ^ 2 ≤ Finset.univ.sup (fun x => F x ^ 2)
    by_cases he : (Finset.univ : Finset I).Nonempty
    · obtain ⟨x, hx, hh⟩ := Finset.exists_mem_eq_sup Finset.univ he F
      rw [hh]
      exact Finset.le_sup (f := fun x => F x ^ 2) hx
    · have h : (Finset.univ : Finset I) = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simp [h]

/-- Absolute row bounds control the labelwise moment of a finite scalar prediction. -/
theorem kernel_norm {I J : Type*} [Fintype J] (hp : 1 ≤ p)
    (P : I → J → ℝ) (f : J → Ω → ℝ) (R : ℝ) (hR : ∀ x, ∑ y, |P x y| ≤ R)
    (x : I) :
    eLpNorm (fun q => ∑ y, P x y * f y q) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal R * pinSup μ p f := by
  have he : (fun q => ∑ y, P x y * f y q) = ∑ y, P x y • f y := by
    ext q
    simp [smul_eq_mul]
  rw [he]
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  calc
    _ ≤ ∑ y, ENNReal.ofReal |P x y| * pinSup μ p f := by
      apply Finset.sum_le_sum
      intro y hy
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
      exact mul_le_mul' le_rfl (Finset.le_sup
        (f := fun y => eLpNorm (f y) (ENNReal.ofReal p) μ) hy)
    _ = ENNReal.ofReal (∑ y, |P x y|) * pinSup μ p f := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun y _ => abs_nonneg _)]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (hR x)) le_rfl

/-- Telescoping a scalar field through finite predictions with uniformly bounded
absolute rows transfers the terminal and accumulated error moments to the initial level. -/
theorem telescope {G : ℕ → Type*} [∀ j, Fintype (G j)] (hp : 1 ≤ p)
    (i k : ℕ) (hi : i ≤ k)
    (T : ∀ j, G i → G j → ℝ) (P : ∀ j, G j → G (j + 1) → ℝ)
    (f : ∀ j, G j → Ω → ℝ) (R : ℝ) (a : ℕ → ℝ≥0∞)
    (hT : ∀ j, i ≤ j → j < k → ∀ x y,
      T (j + 1) x y = ∑ z, T j x z * P j z y)
    (hId : ∀ x q, (∑ y, T i x y * f i y q) = f i x q)
    (hR : ∀ j, i ≤ j → j ≤ k → ∀ x, ∑ y, |T j x y| ≤ R)
    (he : ∀ j, i ≤ j → j < k →
      pinSup μ p (fun x q => f j x q - ∑ y, P j x y * f (j + 1) y q) ≤ a j) :
    pinSup μ p (f i) ≤ ENNReal.ofReal R *
      (pinSup μ p (f k) + ∑ j ∈ Finset.Ico i k, a j) := by
  have h j (hj : j ≤ k) : i ≤ j → ∀ x,
      eLpNorm (fun q => ∑ y, T j x y * f j y q) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal R * (pinSup μ p (f k) + ∑ l ∈ Finset.Ico j k, a l) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro hix x
      simpa only [Finset.Ico_self, Finset.sum_empty, add_zero] using
        kernel_norm hp (T k) (f k) R (hR k hix le_rfl) x
    | of_succ j hj ih =>
      intro hij x
      let e : G j → Ω → ℝ := fun y q => f j y q - ∑ z, P j y z * f (j + 1) z q
      have heq : (fun q => ∑ y, T j x y * f j y q) =
          (fun q => ∑ y, T (j + 1) x y * f (j + 1) y q) +
            (fun q => ∑ y, T j x y * e y q) := by
        funext q
        simp only [Pi.add_apply, hT j hij hj x, Finset.sum_mul, e, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun y z => T j x z * (P j z y * f (j + 1) y q))]
        ring
      rw [heq]
      refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
      calc
        _ ≤ ENNReal.ofReal R * (pinSup μ p (f k) + ∑ l ∈ Finset.Ico (j+1) k, a l) +
            ENNReal.ofReal R * a j := add_le_add (ih (by omega) x)
              ((kernel_norm hp (T j) e R (hR j hij hj.le) x).trans
                (mul_le_mul' le_rfl (he j hij hj)))
        _ = _ := by rw [Finset.sum_eq_sum_Ico_succ_bot hj, ← mul_add]; ac_rfl
  apply Finset.sup_le
  intro x _
  have hh := h i hi le_rfl x
  simpa only [hId] using hh

/-- On a probability space a pointwise norm bound is also a bound of the maximal moment. -/
theorem sup_of_pointwise {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [IsProbabilityMeasure μ] (f : I → Ω → E) {B : ℝ}
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ) (h : ∀ i q, ‖f i q‖ ≤ B) :
    pinSup μ p f ≤ ENNReal.ofReal B := by
  apply Finset.sup_le
  intro i _
  simpa using eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
    (hf i).aestronglyMeasurable (Filter.Eventually.of_forall (h i))

end SigmaModel.PinPreliminary

