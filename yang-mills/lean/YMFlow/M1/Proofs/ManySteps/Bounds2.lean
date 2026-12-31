module

public import YMFlow.M1.Proofs.ManySteps.Bounds

/-!
# The bounds on the constant term and on `Q - Q(0)`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {d : ℕ}

/-- The total constant bounding the weighted norms of all the forms `R^k`. -/
def Mtot (d : ℕ) (M : ℕ → ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1), ((k + r).choose k : ℝ) * mprod M r

theorem Mtot_pos {M : ℕ → ℝ} (hM : ∀ n, 0 ≤ M n) : 0 < Mtot d M := by
  have h := mprod_nonneg hM
  unfold Mtot
  have : 0 ≤ ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
      ((k + r).choose k : ℝ) * mprod M r :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ => by have := h r; positivity
  linarith

section Q

variable {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)} {M : ℕ → ℝ}
  {ν : ℝ} {P : Poly N d}

theorem onorm_Rk_le_Mtot (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 ≤ ν)
    (hP : P.wnorm ν ≤ 1) (k : ℕ) : (Rk μ Zt P k).onorm ν ≤ ENNReal.ofReal (Mtot d M) := by
  have hPt : P.wnorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  by_cases hk : k ≤ d
  · refine (onorm_Rk_le hZm hM hν hPt k).trans ?_
    calc ENNReal.ofReal (∑ r ∈ Finset.range (d + 1), ((k + r).choose k : ℝ) * mprod M r) *
          P.wnorm ν
        ≤ ENNReal.ofReal (Mtot d M) * 1 := by
          gcongr
          unfold Mtot
          have h := mprod_nonneg (fun n => momBound_nonneg hM n)
          have : ∑ r ∈ Finset.range (d + 1), ((k + r).choose k : ℝ) * mprod M r ≤
              ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
                ((k + r).choose k : ℝ) * mprod M r :=
            Finset.single_le_sum (f := fun k => ∑ r ∈ Finset.range (d + 1),
              ((k + r).choose k : ℝ) * mprod M r)
              (fun k _ => Finset.sum_nonneg fun r _ => by have := h r; positivity)
              (Finset.mem_range.2 (by omega))
          linarith
      _ = _ := mul_one _
  · rw [Rk_eq_zero k (by omega)]
    have : Form.onorm ν (0 : Form N k) = 0 := by simp [Form.onorm]
    rw [this]
    exact zero_le

end Q

section Pull

variable {p : BlockParams}

/-- The pull back of a form of degree zero is the form itself. -/
theorem pullJ_zero (F : Form N 0) (m j : ℕ) (es : Fin 0 → Link ℤ) :
    F.pullJ p m j es = F es := by
  have hu : ∀ es' : Fin 0 → Link ℤ, es' = es := fun es' => funext fun i => i.elim0
  unfold Form.pullJ
  rw [tsum_eq_single es (fun b hb => absurd (hu b) hb)]
  simp

theorem onorm_zero_le_of_const (F : Form N 0) {ν : ℝ} (es : Fin 0 → Link ℤ) :
    ((‖F es‖₊ : ℝ≥0∞)) ≤ F.onorm ν := by
  unfold Form.onorm
  refine le_trans ?_ (ENNReal.le_tsum es)
  have : tupleRadius es = 0 := by
    unfold tupleRadius
    simp
  rw [this]
  simp

theorem onorm_zero_ne_top_of_ne_top (F : Form N 0) {ν : ℝ} (es : Fin 0 → Link ℤ) :
    F.onorm ν ≠ ⊤ := by
  have hu : ∀ es' : Fin 0 → Link ℤ, es' = es := fun es' => funext fun i => i.elim0
  unfold Form.onorm
  rw [tsum_eq_single es (fun b hb => absurd (hu b) hb)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top

end Pull

section QB

variable {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)} {M : ℕ → ℝ}
  {ν : ℝ} {P : Poly N d} {p : BlockParams}

theorem Qpoly_const_le {m i : ℕ} {R0 : ℝ} (hR0 : RowQ (Jmulti p m i) 0 R0)
    (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν) (hP1 : P.wnorm ν ≤ 1) :
    |(Qpoly μ Zt P p m i hR0 hZm hM hν (ne_top_of_le_ne_top ENNReal.one_ne_top hP1)).const| ≤
      Mtot d M := by
  set Q := Qpoly μ Zt P p m i hR0 hZm hM hν (ne_top_of_le_ne_top ENNReal.one_ne_top hP1)
  have hcoef : Q.coef 0 = (Rk μ Zt P 0).pullJ p m i := rfl
  set es0 : Fin 0 → Link ℤ := fun i => i.elim0
  have h1 : |Q.const| ≤ ‖Q.coef 0 es0‖ := by
    unfold Poly.const
    have := (Q.coef 0 es0).le_opNorm (fun i => i.elim0)
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.norm_eq_abs] at this
    exact this
  rw [hcoef, pullJ_zero] at h1
  refine h1.trans ?_
  have h2 := (onorm_zero_le_of_const (Rk μ Zt P 0) (ν := ν) es0).trans
    (onorm_Rk_le_Mtot hZm hM hν.le hP1 0)
  have h3 : ENNReal.ofReal ‖Rk μ Zt P 0 es0‖ ≤ ENNReal.ofReal (Mtot d M) := by
    rw [ofReal_norm]; exact h2
  exact (ENNReal.ofReal_le_ofReal_iff (Mtot_pos (fun n => momBound_nonneg hM n)).le).1 h3

theorem Qpoly_wnormNC_le {m i : ℕ} {R0 : ℝ} (hR0 : RowQ (Jmulti p m i) 0 R0)
    (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν) (hP1 : P.wnorm ν ≤ 1)
    (hPv : P.VanishesOnGrad) (hZg : ∀ᵐ ω ∂μ, GrowsPoly (Zt ω)) {ν' cs Cs : ℝ}
    (hS : ∀ l, 1 ≤ l → l ≤ d → ∀ (m j : ℕ) (F : Form N l), F.VanishesOnGrad → F.onorm ν ≤ 1 →
      (F.pullJ p m j).onorm ν' ≤ ENNReal.ofReal (Cs * Real.exp (-(cs * j)))) :
    (Qpoly μ Zt P p m i hR0 hZm hM hν (ne_top_of_le_ne_top ENNReal.one_ne_top hP1)).wnormNC ν' ≤
      ENNReal.ofReal (d * (Mtot d M * (Cs * Real.exp (-(cs * i))))) := by
  have hPt := ne_top_of_le_ne_top ENNReal.one_ne_top hP1
  have hpos := Mtot_pos (d := d) (fun n => momBound_nonneg hM n)
  unfold Poly.wnormNC
  have hterm : ∀ l ∈ Finset.Ico 1 (d + 1), (∑' es : Fin l → Link ℤ,
      ENNReal.ofReal (Real.exp (ν' * tupleRadius es)) *
        (‖(Qpoly μ Zt P p m i hR0 hZm hM hν hPt).coef l es‖₊ : ℝ≥0∞)) ≤
      ENNReal.ofReal (Mtot d M * (Cs * Real.exp (-(cs * i)))) := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    have hv := Rk_vanishesOnGrad hZm hM hν hPt hPv hZg l
    exact onorm_pullJ_le hpos (Rk μ Zt P l) hv (onorm_Rk_le_Mtot hZm hM hν.le hP1 l)
      (fun m j F hF1 hF2 => hS l hl.1 (by omega) m j F hF1 hF2) m i
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  simp only [Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp

theorem Qpoly_wnorm_ne_top {m i : ℕ} {R0 : ℝ} (hR0 : RowQ (Jmulti p m i) 0 R0)
    (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν) (hP1 : P.wnorm ν ≤ 1)
    (hPv : P.VanishesOnGrad) (hZg : ∀ᵐ ω ∂μ, GrowsPoly (Zt ω)) {ν' cs Cs : ℝ}
    (hS : ∀ l, 1 ≤ l → l ≤ d → ∀ (m j : ℕ) (F : Form N l), F.VanishesOnGrad → F.onorm ν ≤ 1 →
      (F.pullJ p m j).onorm ν' ≤ ENNReal.ofReal (Cs * Real.exp (-(cs * j)))) :
    (Qpoly μ Zt P p m i hR0 hZm hM hν (ne_top_of_le_ne_top ENNReal.one_ne_top hP1)).wnorm ν' ≠
      ⊤ := by
  have hPt := ne_top_of_le_ne_top ENNReal.one_ne_top hP1
  have hpos := Mtot_pos (d := d) (fun n => momBound_nonneg hM n)
  unfold Poly.wnorm
  refine (ENNReal.sum_ne_top).2 fun l hl => ?_
  rw [Finset.mem_range] at hl
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · exact onorm_zero_ne_top_of_ne_top _ (fun i => i.elim0)
  · have hv := Rk_vanishesOnGrad hZm hM hν hPt hPv hZg l
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (onorm_pullJ_le hpos (Rk μ Zt P l) hv (onorm_Rk_le_Mtot hZm hM hν.le hP1 l)
        (fun m j F hF1 hF2 => hS l hl1 (by omega) m j F hF1 hF2) m i)

end QB

end YMFlow.M1.ManySteps
