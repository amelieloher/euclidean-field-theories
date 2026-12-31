module

public import YMFlow.M1.Statements.Gauss
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Lib.OneStep.OneStep05

/-!
# Kcompare, helper: periodic kernels and the norm `‖·‖_(4)` (Step 4 of the note)

* `RowBound K ν W`: every row of `K` has `Σ_{e'} e^{ν|e-e'|} |K(e,e')| ≤ W` (a consequence of
  `‖K‖_ν ≤ W`, `rowBound_of_wnorm`).
* `perKern_approx`: for a translation invariant kernel with `RowBound`, the periodic kernel at the
  projections of two links at distance at most `L/2` differs from `K(e,e')` by at most `e^{-νL/2}W`.
* `norm4_le_near_far`: the near part and the far part of `‖F‖_(4)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Kcompare

/-- `x⁴ ≤ 24 eˣ` in the form `(1+d)⁴ ≤ 24 (2/ν)⁴ e^{ν/2} e^{νd/2}`. -/
theorem pow4_le_exp {ν d : ℝ} (hν : 0 < ν) (hd : 0 ≤ d) :
    (1 + d) ^ 4 ≤ 24 * (2 / ν) ^ 4 * Real.exp (ν / 2) * Real.exp (ν * d / 2) := by
  have h := Real.pow_div_factorial_le_exp (x := ν * (1 + d) / 2) (by positivity) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have he : Real.exp (ν * (1 + d) / 2) = Real.exp (ν / 2) * Real.exp (ν * d / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hx : (1 + d) ^ 4 = (2 / ν) ^ 4 * (ν * (1 + d) / 2) ^ 4 := by
    field_simp
  rw [hx]
  have : (ν * (1 + d) / 2) ^ 4 ≤ 24 * (Real.exp (ν / 2) * Real.exp (ν * d / 2)) := by
    rw [← he]; linarith [h]
  calc (2 / ν) ^ 4 * (ν * (1 + d) / 2) ^ 4 ≤ (2 / ν) ^ 4 * (24 * (Real.exp (ν / 2) * Real.exp (ν * d / 2))) := by
        gcongr
    _ = _ := by ring

/-- The links within distance `R` of `e`: the translate of `ballLinks ⌊R⌋₊`. -/
def nearLinks (e : Link ℤ) (R : ℝ) : Finset (Link ℤ) :=
  (ballLinks ⌊R⌋₊).image fun f => (f.1 + e.1, f.2)

theorem mem_nearLinks {e e' : Link ℤ} {R : ℝ} (h : (ldist e e' : ℝ) ≤ R) :
    e' ∈ nearLinks e R := by
  refine Finset.mem_image.2 ⟨(e'.1 - e.1, e'.2), ?_, by simp⟩
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ,
    and_true]
  intro i
  have h1 : CoordAbs.cabs (e.1 i - e'.1 i) ≤ ldist e e' :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (e.1 i - e'.1 i)) (Finset.mem_univ i)
  change Int.natAbs _ ≤ _ at h1
  have h2 : ldist e e' ≤ ⌊R⌋₊ := Nat.le_floor h
  have h3 := Int.natAbs_sub_le (e.1 i - e'.1 i) 0
  simp only [Pi.sub_apply]
  omega

theorem card_nearLinks (e : Link ℤ) {R : ℝ} (hR : 0 ≤ R) :
    ((nearLinks e R).card : ℝ) ≤ 4 * (2 * R + 1) ^ 4 := by
  have h1 : (nearLinks e R).card ≤ (ballLinks ⌊R⌋₊).card := Finset.card_image_le
  have h2 : (ballLinks ⌊R⌋₊).card = (2 * ⌊R⌋₊ + 1) ^ 4 * 4 := by
    simp only [ballLinks, Finset.card_product, Fintype.card_piFinset, Int.card_Icc,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2
    omega
  have h3 : ((⌊R⌋₊ : ℕ) : ℝ) ≤ R := Nat.floor_le hR
  calc ((nearLinks e R).card : ℝ) ≤ (((2 * ⌊R⌋₊ + 1) ^ 4 * 4 : ℕ) : ℝ) := by
        exact_mod_cast h2 ▸ h1
    _ = 4 * (2 * (⌊R⌋₊ : ℝ) + 1) ^ 4 := by push_cast; ring
    _ ≤ 4 * (2 * R + 1) ^ 4 := by gcongr

/-- **The near and the far part of `‖F‖_(4)`.** -/
theorem norm4_le_near_far (Fk K1 K2 : Kern) {ν W1 W2 R δ : ℝ} (hν : 0 < ν) (h1 : Lib.OneStep.WRow K1 ν W1)
    (h2 : Lib.OneStep.WRow K2 ν W2) (hF : ∀ e e', |Fk e e'| ≤ |K1 e e'| + |K2 e e'|) (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hnear : ∀ e e', (ldist e e' : ℝ) ≤ R → |Fk e e'| ≤ δ) :
    Fk.norm4 ≤ ENNReal.ofReal (4 * (2 * R + 1) ^ 4 * ((1 + R) ^ 4 * δ) +
      24 * (2 / ν) ^ 4 * Real.exp (ν / 2) * Real.exp (-(ν * R / 2)) * (W1 + W2)) := by
  set Cf := 24 * (2 / ν) ^ 4 * Real.exp (ν / 2) * Real.exp (-(ν * R / 2)) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  unfold Kern.norm4
  refine iSup_le fun e => ?_
  set far : Link ℤ → ℝ := fun e' => Cf * (Real.exp (ν * ldist e e') * |K1 e e'| +
    Real.exp (ν * ldist e e') * |K2 e e'|) with hfar
  have hfar0 : ∀ e', 0 ≤ far e' := fun e' => by positivity
  have hsf : Summable far := ((h1 e).1.add (h2 e).1).mul_left Cf
  have hterm : ∀ e', ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖Fk e e'‖₊ : ℝ≥0∞) ≤
      (if e' ∈ nearLinks e R then ENNReal.ofReal ((1 + R) ^ 4 * δ) else 0) + ENNReal.ofReal (far e') := by
    intro e'
    rw [show (‖Fk e e'‖₊ : ℝ≥0∞) = ENNReal.ofReal |Fk e e'| from Real.enorm_eq_ofReal_abs _,
      ← ENNReal.ofReal_mul (by positivity)]
    by_cases hd : (ldist e e' : ℝ) ≤ R
    · rw [if_pos (mem_nearLinks hd)]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul (by gcongr) (hnear e e' hd) (abs_nonneg _) (by positivity)
    · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      push Not at hd
      have hd0 : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
      have hp := pow4_le_exp hν hd0
      have hexp : Real.exp (ν * ldist e e' / 2) ≤
          Real.exp (-(ν * R / 2)) * Real.exp (ν * ldist e e') := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith
      calc (1 + (ldist e e' : ℝ)) ^ 4 * |Fk e e'| ≤
            (24 * (2 / ν) ^ 4 * Real.exp (ν / 2) * (Real.exp (-(ν * R / 2)) *
              Real.exp (ν * ldist e e'))) * (|K1 e e'| + |K2 e e'|) := by
            gcongr
            · exact hp.trans (by gcongr)
            · exact hF e e'
        _ = far e' := by rw [hfar, hCf]; ring
  calc (∑' e', ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖Fk e e'‖₊ : ℝ≥0∞))
      ≤ ∑' e', ((if e' ∈ nearLinks e R then ENNReal.ofReal ((1 + R) ^ 4 * δ) else 0) +
          ENNReal.ofReal (far e')) := ENNReal.tsum_le_tsum hterm
    _ = (∑' e', if e' ∈ nearLinks e R then ENNReal.ofReal ((1 + R) ^ 4 * δ) else 0) +
          ∑' e', ENNReal.ofReal (far e') := ENNReal.tsum_add
    _ ≤ ENNReal.ofReal (4 * (2 * R + 1) ^ 4 * ((1 + R) ^ 4 * δ)) + ENNReal.ofReal (Cf * (W1 + W2)) := by
        gcongr
        · rw [tsum_eq_sum (s := nearLinks e R) (fun b hb => if_neg hb), Finset.sum_ite_mem,
            Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_right (card_nearLinks e hR) (by positivity)
        · rw [← ENNReal.ofReal_tsum_of_nonneg hfar0 hsf]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hfar, tsum_mul_left, Summable.tsum_add (h1 e).1 (h2 e).1]
          gcongr
          · exact (h1 e).2
          · exact (h2 e).2
    _ = _ := by
        have hW1 : 0 ≤ W1 := (tsum_nonneg fun _ => by positivity).trans (h1 e).2
        have hW2 : 0 ≤ W2 := (tsum_nonneg fun _ => by positivity).trans (h2 e).2
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end YMFlow.M1.Kcompare
