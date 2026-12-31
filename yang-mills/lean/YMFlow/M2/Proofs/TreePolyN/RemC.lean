module

public import YMFlow.M2.Proofs.TreePolyN.RemB
import YMFlow.Lib.Taylor.Taylor03

/-!
# TreePolyN: (iii), assembly of the remainder estimate
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset
open scoped ENNReal

variable {N : ℕ}

/-- The constant of the near part. -/
def Cnear (N d n : ℕ) : ℝ :=
  2 * ((d + 1) * ((Fintype.card (LieIdx N) : ℝ) + 1) ^ d) * (CL N / (2 * cst N) + 1) ^ d /
    (2 * cst N) ^ (n + 1)

/-- The constant of the far part. -/
def Cfar' (N : ℕ) (ν : ℝ) (d n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), ∑ l ∈ range (d + 1), Cfar N ν k l * (Fintype.card (LieIdx N) : ℝ) ^ l

private theorem sumQ_le (hPS : M2.NormEquiv.PartSum N) {ν : ℝ} (hν : 0 < ν) {P : ZPoly N}
    (hP : ZPoly.wnorm ν P ≠ ⊤) (R : ℕ) {d l : ℕ} (hl : l ≤ d) :
    ∑' y : Fin l → Lib.Taylor.Slot N, |boxP R P l y| ≤
      ((Fintype.card (LieIdx N) : ℝ) + 1) ^ d * (ZPoly.wnorm ν P).toReal := by
  have hG := (growth_of_wnorm hPS hν hP).summable l
  have hw : 0 ≤ (ZPoly.wnorm ν P).toReal := ENNReal.toReal_nonneg
  refine (Summable.tsum_le_tsum (abs_boxP_le R P l)
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_boxP_le R P l) hG) hG).trans
    ((real_sum hPS hν hP l).trans (mul_le_mul_of_nonneg_right ?_ hw))
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (LieIdx N))]) hl)

private theorem term1_le (hPS : M2.NormEquiv.PartSum N) (hN : 2 ≤ N) {ν : ℝ} (hν : 0 < ν)
    {P : ZPoly N} (hP : ZPoly.wnorm ν P ≠ ⊤) {d : ℕ} (n R : ℕ) {r₀ s : ℝ} (hR : 1 ≤ R)
    (hr : 1 ≤ r₀) (hs : 0 < s) :
    2 * (∑ l ∈ range (d + 1), (∑' y : Fin l → Lib.Taylor.Slot N, |boxP R P l y|) *
        (CL N / (2 * cst N / (R * r₀))) ^ l) * (s / (2 * cst N / (R * r₀))) ^ (n + 1) ≤
      Cnear N d n * (ZPoly.wnorm ν P).toReal * (((R : ℝ) * r₀) ^ (d + n + 1) * s ^ (n + 1)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hX : 1 ≤ (R : ℝ) * r₀ := by nlinarith
  have hc := cst_pos hN
  have hCL := CL_nonneg (N := N)
  have hw : 0 ≤ (ZPoly.wnorm ν P).toReal := ENNReal.toReal_nonneg
  set X := (R : ℝ) * r₀
  set T := 2 * cst N
  have hT : 0 < T := by positivity
  set D := ((Fintype.card (LieIdx N) : ℝ) + 1)
  set w := (ZPoly.wnorm ν P).toReal
  have hCn : Cnear N d n = 2 * ((d + 1) * D ^ d) * (CL N / T + 1) ^ d / T ^ (n + 1) := rfl
  have hT0 : T ≠ 0 := hT.ne'
  have hX0 : X ≠ 0 := by positivity
  have hB : 1 ≤ (CL N / T + 1) * X := by
    have : 1 ≤ CL N / T + 1 := by have := div_nonneg hCL hT.le; linarith
    nlinarith
  have hsum : ∑ l ∈ range (d + 1), (∑' y : Fin l → Lib.Taylor.Slot N, |boxP R P l y|) * (CL N / (T / X)) ^ l ≤
      ∑ _l ∈ range (d + 1), D ^ d * w * ((CL N / T + 1) * X) ^ d := by
    refine Finset.sum_le_sum fun l hl => ?_
    rw [mem_range] at hl
    refine mul_le_mul (sumQ_le hPS hν hP R (by omega)) ?_ (by positivity) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) ?_ l).trans (pow_le_pow_right₀ hB (by omega))
    rw [div_div_eq_mul_div, add_mul, one_mul, mul_div_right_comm]
    linarith
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hsum
  calc 2 * (∑ l ∈ range (d + 1), (∑' y : Fin l → Lib.Taylor.Slot N, |boxP R P l y|) * (CL N / (T / X)) ^ l) *
        (s / (T / X)) ^ (n + 1)
      ≤ 2 * (((d + 1 : ℕ) : ℝ) * (D ^ d * w * ((CL N / T + 1) * X) ^ d)) * (s / (T / X)) ^ (n + 1) := by
        gcongr
    _ = Cnear N d n * w * (X ^ (d + n + 1) * s ^ (n + 1)) := by
        clear_value X T D w
        rw [hCn, div_div_eq_mul_div, mul_pow (CL N / T + 1) X d]
        push_cast
        ring

private theorem term2_le {ν : ℝ} (hν : 0 < ν) (hPS : M2.NormEquiv.PartSum N) (hN : 2 ≤ N)
    {P : ZPoly N} (hP : ZPoly.wnorm ν P ≠ ⊤) {d : ℕ} (hd : P.DegLE d) (n R : ℕ) {r₀ s : ℝ}
    (hR : 1 ≤ R) (hr : 1 ≤ r₀) (hs : 0 < s) (hsc : s ≤ cst N / (R * r₀)) {A : Field ℤ (Lie N)}
    (hA : ∀ e, ‖A e‖ ≤ r₀) :
    |∑ k ∈ range (n + 1), s ^ k * (aK (boxP R P) A k - aK P A k)| ≤
      Cfar' N ν d n * (ZPoly.wnorm ν P).toReal * (r₀ ^ (d + n) * Real.exp (-(ν * R / 2))) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs1 : s ≤ 1 := hsc.trans ((div_le_one (by nlinarith)).2 (by nlinarith [cst_le_one hN]))
  have hw : 0 ≤ (ZPoly.wnorm ν P).toReal := ENNReal.toReal_nonneg
  have hws := fun l => real_wsum (N := N) hPS hP l
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold Cfar'
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mem_range] at hk
  rw [abs_mul, abs_of_pos (pow_pos hs _), abs_sub_comm]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.le hs1)).trans ?_
  refine (far_bound hν hd (fun l => (hws l).1) hr hA R k).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [mem_range] at hl
  have hC := Cfar_nonneg (N := N) hν k l
  have h1 : r₀ ^ (k + l) ≤ r₀ ^ (d + n) := pow_le_pow_right₀ hr (by omega)
  have h2 := (hws l).2
  have he := Real.exp_pos (-(ν * R / 2))
  have hr0 : 0 ≤ r₀ := by linarith
  calc r₀ ^ (k + l) * Cfar N ν k l * Real.exp (-(ν * R / 2)) *
        ∑' y : Fin l → Lib.Taylor.Slot N, Real.exp (ν * rad y) * |P l y|
      ≤ r₀ ^ (d + n) * Cfar N ν k l * Real.exp (-(ν * R / 2)) *
        ((Fintype.card (LieIdx N) : ℝ) ^ l * (ZPoly.wnorm ν P).toReal) := by
        gcongr
    _ = _ := by ring

/-- **(iii)**: the Taylor remainder of `P(1_Y 𝒲^s A)`. -/
theorem clause_iii (hPS : M2.NormEquiv.PartSum N) (hN : 2 ≤ N) {ν : ℝ} (hν : 0 < ν) (d n : ℕ) :
    ∃ C : ℝ, ∀ (R : ℕ) (r₀ : ℝ), 1 ≤ R → 1 ≤ r₀ →
      ∀ P : ZPoly N, P.DegLE d → P.IsSymm → ZPoly.wnorm ν P ≠ ⊤ →
      ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → (∀ e, ‖A e‖ ≤ r₀) →
      ∀ s : ℝ, 0 < s → s ≤ cst N / (R * r₀) →
        |P.eval (boxRestrict R (Wfill s A)) - ∑ k ∈ Finset.range (n + 1), s ^ k * compW P k A| ≤
          C * (ZPoly.wnorm ν P).toReal *
            (((R : ℝ) * r₀) ^ (d + n + 1) * s ^ (n + 1) + r₀ ^ (d + n) * Real.exp (-(ν * R / 2))) := by
  refine ⟨Cnear N d n + Cfar' N ν d n, fun R r₀ hR hr P hd _ hP A hAf hA s hs hsc => ?_⟩
  have hG := growth_of_wnorm hPS hν hP
  have hQs : ∀ l, Summable fun y : Fin l → Lib.Taylor.Slot N => |boxP R P l y| := fun l =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_boxP_le R P l) (hG.summable l)
  have hcomp : ∀ k, compW P k A = aK P A k := by
    obtain ⟨t, ht, hσ⟩ := fin_weight A hAf
    exact (analytic_compW hd hG.summable A (φ := fun x => |Lib.Taylor.coord A x|) (fun _ => abs_nonneg _)
      (fun _ => le_rfl) ht (fun _ _ _ _ => hσ _ _)).2
  simp only [hcomp]
  rw [eval_box hd]
  have e : (boxP R P).eval (Wfill s A) - ∑ k ∈ range (n + 1), s ^ k * aK P A k =
      ((boxP R P).eval (Wfill s A) - ∑ k ∈ range (n + 1), s ^ k * aK (boxP R P) A k) +
        ∑ k ∈ range (n + 1), s ^ k * (aK (boxP R P) A k - aK P A k) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  have h1 := (box_remainder hN (boxP_degLE hd) hQs (fun l y hy => boxP_ne hy) hR hr hA hs hsc n).trans
    (term1_le hPS hN hν hP n R hR hr hs)
  have h2 := term2_le hν hPS hN hP hd n R hR hr hs hsc hA
  have hw : 0 ≤ (ZPoly.wnorm ν P).toReal := ENNReal.toReal_nonneg
  have hC1 : 0 ≤ Cnear N d n := by
    unfold Cnear
    have := cst_pos hN
    have := CL_nonneg (N := N)
    positivity
  have hC2 : 0 ≤ Cfar' N ν d n :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (Cfar_nonneg hν k l) (by positivity)
  have hU : 0 ≤ ((R : ℝ) * r₀) ^ (d + n + 1) * s ^ (n + 1) := by
    have : (0 : ℝ) ≤ r₀ := by linarith
    positivity
  have hV : 0 ≤ r₀ ^ (d + n) * Real.exp (-(ν * R / 2)) := by
    have : (0 : ℝ) ≤ r₀ := by linarith
    positivity
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [mul_nonneg hC1 hw, mul_nonneg hC2 hw, mul_nonneg (mul_nonneg hC1 hw) hV,
    mul_nonneg (mul_nonneg hC2 hw) hU]

end YMFlow.M2.Proofs.TreePolyN
