module

public import YMFlow.Paper.Defs.S11
public import Mathlib.Analysis.Complex.Exponential

/-!
# l.fieldmaxwell: weighted summability of the coefficients of a density

From (e.densitydecay): `Σ_{e,e'} (1 + |e| + |e'|)^4 ‖𝔣_2(e,e')‖ < ∞`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.FieldMaxwell

open YMFlow

variable {N : ℕ}

private theorem pdist_le_diam (es : Fin 2 → Link ℤ) (i : Fin 2) :
    pdist (es i).1 0 ≤ tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin 3 → Link ℤ) := by
  unfold tupleDiam
  have := Finset.le_sup
    (f := fun st : Fin 3 × Fin 3 => ldist ((Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin 3 → Link ℤ) st.1)
      ((Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin 3 → Link ℤ) st.2)) (Finset.mem_univ (i.succ, 0))
  simpa [ldist] using this

/-- The weight `(1 + |e| + |e'|)^4` of a pair of links. -/
def wt (es : Fin 2 → Link ℤ) : ℝ := ((1 : ℝ) + pdist (es 0).1 0 + pdist (es 1).1 0) ^ 4

theorem wt_nonneg (es : Fin 2 → Link ℤ) : 0 ≤ wt es := by unfold wt; positivity

private theorem poly_le_exp {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    (1 + 2 * D) ^ 4 ≤ 24 * (2 / c) ^ 4 * Real.exp (c / 2) * Real.exp (c * D) := by
  have h := Real.pow_div_factorial_le_exp (x := c / 2 * (1 + 2 * D)) (by positivity) 4
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add, show c / 2 + c * D = c / 2 * (1 + 2 * D) by ring]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, div_le_iff₀ (by norm_num)] at h
  have e1 : (1 + 2 * D) ^ 4 = (2 / c) ^ 4 * (c / 2 * (1 + 2 * D)) ^ 4 := by
    field_simp
  rw [e1]
  have : 0 ≤ (2 / c) ^ 4 := by positivity
  nlinarith

/-- **Weighted summability** (e.densitydecay): `Σ_{e,e'} (1+|e|+|e'|)^4 ‖𝔣_2(e,e')‖ < ∞`. -/
theorem summable_wt {f : (l : ℕ) → Form N l} (hf : IsDensity f) :
    Summable fun es : Fin 2 → Link ℤ => wt es * ‖f 2 es‖ := by
  obtain ⟨-, c, hc, hs⟩ := hf 2 (by norm_num)
  refine Summable.of_nonneg_of_le
    (fun es => mul_nonneg (wt_nonneg es) (ContinuousMultilinearMap.opNorm_nonneg _)) (fun es => ?_)
    (hs.mul_left (24 * (2 / c) ^ 4 * Real.exp (c / 2)))
  set D : ℕ := tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin 3 → Link ℤ)
  have h0 : (pdist (es 0).1 0 : ℝ) ≤ D := by exact_mod_cast pdist_le_diam es 0
  have h1 : (pdist (es 1).1 0 : ℝ) ≤ D := by exact_mod_cast pdist_le_diam es 1
  have hw : wt es ≤ (1 + 2 * (D : ℝ)) ^ 4 := by
    unfold wt
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have := poly_le_exp hc (Nat.cast_nonneg D)
  calc wt es * ‖f 2 es‖ ≤ (1 + 2 * (D : ℝ)) ^ 4 * ‖f 2 es‖ :=
        mul_le_mul_of_nonneg_right hw (ContinuousMultilinearMap.opNorm_nonneg _)
    _ ≤ (24 * (2 / c) ^ 4 * Real.exp (c / 2) * Real.exp (c * D)) * ‖f 2 es‖ :=
        mul_le_mul_of_nonneg_right this (ContinuousMultilinearMap.opNorm_nonneg _)
    _ = _ := by ring

theorem one_le_wt (es : Fin 2 → Link ℤ) : 1 ≤ wt es := by
  unfold wt
  have h0 : (0 : ℝ) ≤ pdist (es 0).1 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ pdist (es 1).1 0 := Nat.cast_nonneg _
  exact one_le_pow₀ (by linarith)

theorem base_pow_le_wt (es : Fin 2 → Link ℤ) {n : ℕ} (hn : n ≤ 4) :
    ((1 : ℝ) + pdist (es 0).1 0 + pdist (es 1).1 0) ^ n ≤ wt es := by
  unfold wt
  have h0 : (0 : ℝ) ≤ pdist (es 0).1 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ pdist (es 1).1 0 := Nat.cast_nonneg _
  exact pow_le_pow_right₀ (by linarith) hn

theorem pdist_le_wt (es : Fin 2 → Link ℤ) (i : Fin 2) : (pdist (es i).1 0 : ℝ) ≤ wt es := by
  have h := base_pow_le_wt es (n := 1) (by norm_num)
  have h0 : (0 : ℝ) ≤ pdist (es 0).1 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ pdist (es 1).1 0 := Nat.cast_nonneg _
  rw [pow_one] at h
  fin_cases i <;> simp <;> linarith

/-- Every family dominated by `C · wt · ‖𝔣_2‖` along an injective map is summable. -/
theorem summable_of_le_wt {f : (l : ℕ) → Form N l} (hf : IsDensity f) {ι : Type*}
    {g : ι → Fin 2 → Link ℤ} (hg : Function.Injective g) {u : ι → ℝ} (C : ℝ)
    (hu : ∀ i, ‖u i‖ ≤ C * (wt (g i) * ‖f 2 (g i)‖)) : Summable u :=
  Summable.of_norm_bounded (((summable_wt hf).comp_injective hg).mul_left C) hu

end YMFlow.M2.Proofs.FieldMaxwell
