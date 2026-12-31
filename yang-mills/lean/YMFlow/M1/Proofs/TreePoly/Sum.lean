module

public import YMFlow.M1.Proofs.TreePoly.Loop
public import YMFlow.M1.Defs.Forms

/-!
# TreePoly, Steps 4 and 5: the polynomial on the box and outside it

For two fields `B₁, B₂` which are close on the links of the box, `B₁` vanishes outside it and `B₂`
grows linearly: `|P(B₁) - P(B₂)| ≤ (M₁ + M₂) ‖P‖°_ν`.
-/

public section

noncomputable section

namespace YMFlow.M1.TreePoly

open YMFlow
open scoped ENNReal NNReal

variable {N d : ℕ}

/-- The term `e^{ν max_i|e_i|} ‖P^{(l)}(e_1,…,e_l)‖` of `‖P‖°_ν`. -/
def wl (P : Poly N d) (ν : ℝ) (l : ℕ) (es : Fin l → Link ℤ) : ℝ :=
  Real.exp (ν * tupleRadius es) * ‖P.coef l es‖

theorem wl_nonneg (P : Poly N d) (ν : ℝ) (l : ℕ) (es : Fin l → Link ℤ) : 0 ≤ wl P ν l es :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg (P.coef l es))

theorem wl_term (P : Poly N d) (ν : ℝ) (l : ℕ) (es : Fin l → Link ℤ) :
    ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (wl P ν l es) := by
  rw [wl, ENNReal.ofReal_mul (Real.exp_pos _).le, ← coe_nnnorm (P.coef l es),
    ENNReal.ofReal_coe_nnreal]

theorem wnorm_eq (P : Poly N d) (ν : ℝ) :
    P.wnorm ν = ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ, ENNReal.ofReal (wl P ν l es) := by
  unfold Poly.wnorm
  simp only [wl_term]

theorem wl_summable {P : Poly N d} {ν : ℝ} (hP : P.wnorm ν ≠ ⊤) {l : ℕ} (hl : l ≤ d) :
    Summable (wl P ν l) := by
  rw [wnorm_eq] at hP
  have h := (ENNReal.sum_ne_top.1 hP) l (Finset.mem_range.2 (by omega))
  have := ENNReal.summable_toReal h
  simpa [ENNReal.toReal_ofReal (wl_nonneg P ν l _)] using this

theorem wnorm_toReal {P : Poly N d} {ν : ℝ} (hP : P.wnorm ν ≠ ⊤) :
    (P.wnorm ν).toReal = ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ, wl P ν l es := by
  rw [wnorm_eq] at hP ⊢
  rw [ENNReal.toReal_sum (fun l hl => ENNReal.sum_ne_top.1 hP l hl)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun es => ENNReal.toReal_ofReal (wl_nonneg P ν l es)

/-- `(8m + 9)^d ≤ C_ν e^{νm/2}`. -/
theorem pow_le_exp {ν : ℝ} (hν : 0 < ν) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (8 * (m : ℝ) + 9) ^ d ≤ C * Real.exp (ν * m / 2) := by
  refine ⟨(d.factorial : ℝ) * (16 / ν) ^ d * Real.exp (9 * ν / 16), by positivity, fun m => ?_⟩
  have hκ : 0 < ν / 16 := by positivity
  have h := Real.pow_div_factorial_le_exp (ν / 16 * (8 * m + 9)) (by positivity) d
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h
  have e1 : Real.exp (ν / 16 * (8 * m + 9)) = Real.exp (ν * m / 2) * Real.exp (9 * ν / 16) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1] at h
  have e2 : (8 * (m : ℝ) + 9) ^ d = (16 / ν) ^ d * ((ν / 16) ^ d * (8 * m + 9) ^ d) := by
    rw [← mul_assoc, ← mul_pow]
    rw [show 16 / ν * (ν / 16) = 1 by field_simp]
    simp
  rw [e2]
  calc (16 / ν) ^ d * ((ν / 16) ^ d * (8 * m + 9) ^ d)
      ≤ (16 / ν) ^ d * (Real.exp (ν * m / 2) * Real.exp (9 * ν / 16) * d.factorial) := by
        gcongr
    _ = _ := by ring

/-- The estimate of one term, for the tuple `es` of links. -/
theorem tuple_diff_le {l : ℕ} (hl : l ≤ d)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (es : Fin l → Link ℤ)
    (B₁ B₂ : Field ℤ (Lie N)) (R : ℕ) (ϱ δ rA Cν ν : ℝ) (hϱ : 1 ≤ ϱ) (hδ : 0 ≤ δ) (hrA : 1 ≤ rA)
    (hν : 0 < ν) (hCν : ∀ m : ℕ, (8 * (m : ℝ) + 9) ^ d ≤ Cν * Real.exp (ν * m / 2))
    (hB₁out : ∀ e, ¬ InBox R e → B₁ e = 0) (hB₁ : ∀ e, InBox R e → ‖B₁ e‖ ≤ ϱ)
    (hB₂in : ∀ e, InBox R e → ‖B₂ e‖ ≤ ϱ) (hdiff : ∀ e, InBox R e → ‖B₁ e - B₂ e‖ ≤ δ)
    (hB₂ : ∀ e : Link ℤ, ‖B₂ e‖ ≤ (8 * (pdist e.1 0 : ℝ) + 9) * rA) :
    |F (fun i => B₁ (es i)) - F (fun i => B₂ (es i))| ≤
      ‖F‖ * (d * ϱ ^ (d - 1) * δ +
        Cν * rA ^ d * Real.exp (-(ν * R / 2)) * Real.exp (ν * tupleRadius es)) := by
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hCν0 : 0 ≤ Cν := by
    have := hCν 0
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at this
    have h9 : (0 : ℝ) < (0 + 9) ^ d := by positivity
    linarith
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg F
  have hrA0 : 0 ≤ rA := by linarith
  by_cases hall : ∀ i, InBox R (es i)
  · rw [← Real.norm_eq_abs]
    refine (F.norm_image_sub_le _ _).trans ?_
    rw [Fintype.card_fin]
    have hm1 : ‖fun i => B₁ (es i)‖ ≤ ϱ :=
      (pi_norm_le_iff_of_nonneg hϱ0).2 fun i => hB₁ _ (hall i)
    have hm2 : ‖fun i => B₂ (es i)‖ ≤ ϱ :=
      (pi_norm_le_iff_of_nonneg hϱ0).2 fun i => hB₂in _ (hall i)
    have hm3 : ‖(fun i => B₁ (es i)) - fun i => B₂ (es i)‖ ≤ δ :=
      (pi_norm_le_iff_of_nonneg hδ).2 fun i => hdiff _ (hall i)
    have hmax : max ‖fun i => B₁ (es i)‖ ‖fun i => B₂ (es i)‖ ≤ ϱ := max_le hm1 hm2
    have h1 : max ‖fun i => B₁ (es i)‖ ‖fun i => B₂ (es i)‖ ^ (l - 1) ≤ ϱ ^ (d - 1) := by
      calc _ ≤ ϱ ^ (l - 1) := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax _
        _ ≤ ϱ ^ (d - 1) := pow_le_pow_right₀ hϱ (by omega)
    have h2 : (l : ℝ) * max ‖fun i => B₁ (es i)‖ ‖fun i => B₂ (es i)‖ ^ (l - 1) ≤ d * ϱ ^ (d - 1) := by
      have : (l : ℝ) ≤ d := by exact_mod_cast hl
      gcongr
    have hmain : ‖F‖ * l * max ‖fun i => B₁ (es i)‖ ‖fun i => B₂ (es i)‖ ^ (l - 1) *
        ‖(fun i => B₁ (es i)) - fun i => B₂ (es i)‖ ≤ ‖F‖ * (d * ϱ ^ (d - 1) * δ) := by
      calc _ = ‖F‖ * ((l : ℝ) * max ‖fun i => B₁ (es i)‖ ‖fun i => B₂ (es i)‖ ^ (l - 1)) *
            ‖(fun i => B₁ (es i)) - fun i => B₂ (es i)‖ := by ring
        _ ≤ ‖F‖ * (d * ϱ ^ (d - 1)) * δ := by gcongr
        _ = _ := by ring
    refine hmain.trans ?_
    have : 0 ≤ (Cν * rA ^ d * Real.exp (-(ν * R / 2)) * Real.exp (ν * tupleRadius es)) := by positivity
    nlinarith
  · obtain ⟨i, hi⟩ := not_forall.1 hall
    have h0 : F (fun j => B₁ (es j)) = 0 := F.map_coord_zero i (hB₁out _ hi)
    rw [h0, zero_sub, abs_neg, ← Real.norm_eq_abs]
    refine (F.le_opNorm _).trans ?_
    set m := tupleRadius es with hm
    have hRm : R ≤ m := (le_pdist_of_not_inBox hi).trans
      (Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ i))
    have hprod : ∏ j, ‖B₂ (es j)‖ ≤ ((8 * (m : ℝ) + 9) * rA) ^ l := by
      calc ∏ j, ‖B₂ (es j)‖ ≤ ∏ _j : Fin l, (8 * (m : ℝ) + 9) * rA := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => (hB₂ _).trans ?_
            have : (pdist (es j).1 0 : ℝ) ≤ m := by
              exact_mod_cast Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ j)
            gcongr
        _ = _ := by simp
    have hbase : 1 ≤ (8 * (m : ℝ) + 9) * rA := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    have hpow : ((8 * (m : ℝ) + 9) * rA) ^ l ≤ Cν * Real.exp (ν * m / 2) * rA ^ d := by
      calc ((8 * (m : ℝ) + 9) * rA) ^ l ≤ ((8 * (m : ℝ) + 9) * rA) ^ d := pow_le_pow_right₀ hbase hl
        _ = (8 * (m : ℝ) + 9) ^ d * rA ^ d := mul_pow _ _ _
        _ ≤ _ := by gcongr; exact hCν m
    have hexp : Real.exp (ν * m / 2) ≤ Real.exp (-(ν * R / 2)) * Real.exp (ν * m) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have : (R : ℝ) ≤ m := by exact_mod_cast hRm
      nlinarith
    calc ‖F‖ * ∏ j, ‖B₂ (es j)‖ ≤ ‖F‖ * (Cν * Real.exp (ν * m / 2) * rA ^ d) :=
          mul_le_mul_of_nonneg_left (hprod.trans hpow) hF0
      _ ≤ ‖F‖ * (Cν * (Real.exp (-(ν * R / 2)) * Real.exp (ν * m)) * rA ^ d) := by gcongr
      _ = ‖F‖ * (Cν * rA ^ d * Real.exp (-(ν * R / 2)) * Real.exp (ν * m)) := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ (d : ℝ) * ϱ ^ (d - 1) * δ := by positivity
        linarith

/-- Steps 4 and 5 of the note (note:1806-1813): `|P(B₁) - P(B₂)| ≤ (M₁ + M₂) ‖P‖°_ν`. -/
theorem poly_diff_le {P : Poly N d} {ν : ℝ} (hP : P.wnorm ν ≠ ⊤)
    (B₁ B₂ : Field ℤ (Lie N)) (R : ℕ) (ϱ δ rA Cν : ℝ) (hϱ : 1 ≤ ϱ) (hδ : 0 ≤ δ) (hrA : 1 ≤ rA)
    (hν : 0 < ν) (hCν : ∀ m : ℕ, (8 * (m : ℝ) + 9) ^ d ≤ Cν * Real.exp (ν * m / 2))
    (hB₁out : ∀ e, ¬ InBox R e → B₁ e = 0) (hB₁ : ∀ e, InBox R e → ‖B₁ e‖ ≤ ϱ)
    (hB₂in : ∀ e, InBox R e → ‖B₂ e‖ ≤ ϱ) (hdiff : ∀ e, InBox R e → ‖B₁ e - B₂ e‖ ≤ δ)
    (hB₂ : ∀ e : Link ℤ, ‖B₂ e‖ ≤ (8 * (pdist e.1 0 : ℝ) + 9) * rA)
    (hA₁ : P.AbsConv B₁) (hA₂ : P.AbsConv B₂) :
    |P.eval B₁ - P.eval B₂| ≤ (d * ϱ ^ (d - 1) * δ +
      Cν * rA ^ d * Real.exp (-(ν * R / 2))) * (P.wnorm ν).toReal := by
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hCν0 : 0 ≤ Cν := by
    have := hCν 0
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at this
    have h9 : (0 : ℝ) < (0 + 9) ^ d := by positivity
    linarith
  have hrA0 : 0 ≤ rA := by linarith
  set M₁ := (d : ℝ) * ϱ ^ (d - 1) * δ with hM₁
  set M₂ := Cν * rA ^ d * Real.exp (-(ν * R / 2)) with hM₂
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hM₂0 : 0 ≤ M₂ := by positivity
  rw [wnorm_toReal hP, Poly.eval, Poly.eval, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have hld : l ≤ d := by have := Finset.mem_range.1 hl; omega
  have hs1 := (hA₁ l).of_abs
  have hs2 := (hA₂ l).of_abs
  rw [← Summable.tsum_sub hs1 hs2]
  have hw := wl_summable hP hld
  have hpt : ∀ es : Fin l → Link ℤ,
      ‖P.coef l es (fun i => B₁ (es i)) - P.coef l es (fun i => B₂ (es i))‖ ≤
        (M₁ + M₂) * wl P ν l es := by
    intro es
    have h := tuple_diff_le hld (P.coef l es) es B₁ B₂ R ϱ δ rA Cν ν hϱ hδ hrA hν hCν hB₁out hB₁
      hB₂in hdiff hB₂
    rw [Real.norm_eq_abs]
    refine h.trans ?_
    have hE : 1 ≤ Real.exp (ν * tupleRadius es) := Real.one_le_exp (by positivity)
    have hF := norm_nonneg (P.coef l es)
    unfold wl
    calc ‖P.coef l es‖ * (M₁ + M₂ * Real.exp (ν * tupleRadius es))
        ≤ ‖P.coef l es‖ * ((M₁ + M₂) * Real.exp (ν * tupleRadius es)) := by
          gcongr
          nlinarith
      _ = _ := by ring
  have := tsum_of_norm_bounded (hw.mul_left (M₁ + M₂)).hasSum hpt
  rw [Real.norm_eq_abs] at this
  rw [tsum_mul_left] at this
  exact this

end YMFlow.M1.TreePoly

end
