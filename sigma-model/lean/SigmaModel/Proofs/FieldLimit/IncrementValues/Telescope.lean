module

public import SigmaModel.Proofs.FieldLimit.IncrementValues.Series
public import SigmaModel.Proofs.FieldLimit.IncrementValues.Scales
public import SigmaModel.Proofs.FieldLimit.IncrementValues.Profiles

/-! The zero-mass level telescope for FieldIncrementValues, L8139–L8142. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldIncrementValuesAux

/-- Telescope the Lp norm in the order from the coarsest scale to the finest. -/
theorem level_telescope {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) (F : ℕ → Ω → E)
    (b : ℕ → ℝ≥0∞)
    (hb : ∀ v < k, eLpNorm (F (k - (v + 1)) - F (k - v)) p μ ≤ b v) :
    eLpNorm (F 0 - F k) p μ ≤ ∑ v ∈ Finset.range k, b v := by
  have h (l : ℕ) (hl : l ≤ k) :
      eLpNorm (F (k - l) - F k) p μ ≤ ∑ v ∈ Finset.range l, b v := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      calc
        _ = eLpNorm ((F (k - l) - F k) +
          (F (k - (l + 1)) - F (k - l))) p μ := by
          congr 1
          abel
        _ ≤ _ := (eLpNorm_add_le hp).trans (add_le_add (ih (by omega)) (hb l (by omega)))
  simpa using h k le_rfl

private theorem scale_weight {L k v : ℕ} (hL : 2 ≤ L) (hv : v ≤ k) :
    (L : ℝ) ^ (k - v) / (L : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ v := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : 0 < (L : ℝ) := by linarith
  rw [show k = k - v + v by omega, pow_add]
  -- Simplify the quotient using the two factors of the grid power.
  have hidx : k - v + v - v = k - v := by omega
  rw [hidx, div_mul_eq_div_div, div_self (pow_ne_zero _ hpos.ne'), one_div, ← inv_pow]
  apply pow_le_pow_left₀ (inv_nonneg.mpr hpos.le)
  rw [← one_div]
  exact (div_le_div_iff₀ hpos (by norm_num)).mpr (by simpa)

private theorem ratio_weight {n L k v : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β : ℝ} {S : ℕ → ℝ} (hS : ∀ j ≤ k, IsRemaining n β ((L : ℝ) ^ j) (S j))
    (hB : 1 ≤ S k) (hv : v < k) :
    (S (k - (v + 1)) / S k) ^ (((n : ℝ) - 2)⁻¹ / 2) ≤
      (Real.sqrt (1 + 2 * stiffGamma n L) * Real.sqrt 2) *
        Real.sqrt (1 + (v : ℝ)) := by
  have h := refinement_ratio hn hL hS hB (i := k - (v + 1)) (by omega)
  rw [show k - (k - (v + 1)) = v + 1 by omega] at h
  push_cast at h
  refine h.trans ?_
  rw [mul_assoc, ← Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num) (1 + (v : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  linarith [Nat.cast_nonneg (α := ℝ) v]

/-- A terminal zero cell and the split bounds control the microscopic value. -/
theorem zero_cell_bound {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {C D : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : ℝ) (R : ℕ) [NeZero R] (B : ℝ) (k : ℕ)
    (S : ℕ → ℝ), 0 < β → 1 ≤ B → S 0 = β → S k = B →
    (∀ i ≤ k, IsRemaining n β ((L : ℝ) ^ i) (S i)) →
    ∀ (f : E2 → ℝ) (V x : ℝ), IsFieldBV f 2 V → 1 ≤ x →
    eLpNorm f 1 volume ≤ 2 → V ≤ D * x →
    (∫ y, f y) = 0 → (∀ y, y ∉ Bg.gridCell 0 1 0 → f y = 0) →
    ∀ p : ℝ, 2 ≤ p →
    (∀ i, 1 ≤ i → i ≤ k →
      eLpNorm (fun q => fieldLevelAverage L β ((L : ℝ) ^ k) B S (i - 1) f q -
        fieldLevelAverage L β ((L : ℝ) ^ k) B S i f q) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤
        ENNReal.ofReal (C * (S (i - 1) / S k) ^ (((n : ℝ) - 2)⁻¹ / 2)) *
          min (eLpNorm f 1 volume) (ENNReal.ofReal ((L : ℝ) ^ i / (L : ℝ) ^ k * V))) →
    eLpNorm (fieldSpinValue (R := R) (n := n) β ((L : ℝ) ^ k) B f)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (K * (1 + Real.log x) ^ (3 / 2 : ℝ)) := by
  obtain ⟨J, hJ, hsum⟩ := refinement_sum
  let G := Real.sqrt (1 + 2 * stiffGamma n L) * Real.sqrt 2
  have hγ := SpinPredictionBounds.gamma_pos hn hL
  have hG : 0 < G := by dsimp [G]; positivity
  let E := max 2 D
  have hE : 0 < E := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C * G * E * J, by positivity, ?_⟩
  intro β R _ B k S hβ hB hS0 hSk hS f V x hf hx hmass hV hfm hfs p hp hsplit
  let μ := torusLaw β R R n
  let F (i : ℕ) := fieldLevelAverage (n := n) (t := R) (w := R) L β ((L : ℝ) ^ k) B S i f
  let b (v : ℕ) := Real.sqrt (1 + (v : ℝ)) * min 1 ((1 / 2 : ℝ) ^ v * x)
  have hb (v : ℕ) : 0 ≤ b v :=
    mul_nonneg (Real.sqrt_nonneg _) (le_min zero_le_one (by positivity))
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsplit' (v : ℕ) (hv : v < k) :
      eLpNorm (F (k - (v + 1)) - F (k - v)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C * G * E * b v) := by
    have hs := hsplit (k - v) (by omega) (by omega)
    rw [show k - v - 1 = k - (v + 1) by omega] at hs
    refine hs.trans ?_
    have hr := ratio_weight hn hL hS (hSk.symm ▸ hB) hv
    have hw : min (eLpNorm f 1 volume)
        (ENNReal.ofReal ((L : ℝ) ^ (k - v) / (L : ℝ) ^ k * V)) ≤
        ENNReal.ofReal (E * min 1 ((1 / 2 : ℝ) ^ v * x)) := by
      have h1 : eLpNorm f 1 volume ≤ ENNReal.ofReal E := by
        refine hmass.trans ?_
        rw [← ENNReal.ofReal_ofNat (n := 2)]
        exact ENNReal.ofReal_le_ofReal (le_max_left 2 D)
      have h2 : (L : ℝ) ^ (k - v) / (L : ℝ) ^ k * V ≤
          E * ((1 / 2 : ℝ) ^ v * x) := by
        calc
          _ ≤ (1 / 2 : ℝ) ^ v * (D * x) :=
            mul_le_mul (scale_weight hL hv.le) hV hf.2.2.2.1 (by positivity)
          _ ≤ _ := by rw [mul_left_comm]; gcongr; exact le_max_right _ _
      rw [mul_min_of_nonneg _ _ hE.le, ENNReal.ofReal_min, mul_one]
      exact min_le_min h1 (ENNReal.ofReal_le_ofReal h2)
    calc
      _ ≤ ENNReal.ofReal (C * (G * Real.sqrt (1 + (v : ℝ)))) *
          ENNReal.ofReal (E * min 1 ((1 / 2 : ℝ) ^ v * x)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr hC.le)) hw
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [b]
        ring
  have ht := level_telescope μ (show 1 ≤ ENNReal.ofReal p by
    exact ENNReal.one_le_ofReal.mpr (by linarith)) k F _ hsplit'
  have hFk : F k = 0 := funext fun q => zero_coarse hfm hfs q hL'
  have hF0 : F 0 = fieldSpinValue β ((L : ℝ) ^ k) B f := funext fun q =>
    level_zero_value L hβ.ne' (pow_pos hL' _) hS0 hf.2.1 q
  rw [hFk, hF0, sub_zero] at ht
  refine ht.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => by positivity : ∀ v ∈ Finset.range k,
    0 ≤ C * G * E * b v), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (by
    rw [mul_assoc (C * G * E)]
    exact mul_le_mul_of_nonneg_left (hsum x hx k) (by positivity))

end SigmaModel.FieldIncrementValuesAux
