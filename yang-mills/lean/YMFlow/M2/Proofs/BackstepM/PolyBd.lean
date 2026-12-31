module

public import YMFlow.Lib.Misc.PJ1
public import YMFlow.Lib.Poly.PJ3
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.M2.Proofs.BackstepM.Restr

/-!
# BackstepM, helper: the size of the value of a polynomial, and its dependence on the far links

For a polynomial `G` on `ℤ⁴` of degree at most `D` with `‖G‖°_ν ≤ C`:
* `|G(A)| ≤ C (1 + M)^D` for `|A| ≤ M`;
* if `A` and `A'` agree on the links of the box of radius `R` and are bounded by `M`, then
  `|G(A) - G(A')| ≤ 2 C e^{-νR} (1 + M)^D` ("The field `B` and its periodic extension agree at the links with
  distance less than `cL'` from the origin", 12:177).
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open YMFlow YMFlow.Lib.Poly YMFlow.Lib.Misc
open scoped ENNReal

variable {N : ℕ}

/-- `|G(A)| ≤ C (1 + M)^D` for `‖G‖°_ν ≤ C`, `ν ≥ 0`, and `|A| ≤ M`. -/
theorem zeval_le {G : ZPoly N} {D : ℕ} (hd : G.DegLE D) (hS : G.IsSymm) {ν C : ℝ} (hν : 0 ≤ ν)
    (hC : 0 ≤ C) (hG : ZPoly.wnorm ν G ≤ ENNReal.ofReal C) {A : Field ℤ (Lie N)} {M : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ M) : |G.eval A| ≤ C * (1 + M) ^ D := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA (0, 0))
  have hn : ZPoly.wnorm ν G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG
  have h0 : (YMFlow.Lib.Taylor.toPoly G hd hS).wnorm 0 ≤ ENNReal.ofReal C :=
    ((YMFlow.Lib.Taylor.wnorm_toPoly G hd hS 0).trans (YMFlow.Lib.Poly.wnorm_mono hν G)).trans hG
  rw [← YMFlow.Lib.Taylor.eval_toPoly G hd hS (summable_coef hν hn) A M hA]
  refine (YMFlow.Lib.Poly.abs_eval_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0) hA).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hC h0) (by positivity)

/-- The sum of the values converges absolutely at a bounded field. -/
theorem summable_zeval {G : ZPoly N} {ν : ℝ} (hν : 0 ≤ ν) (hG : ZPoly.wnorm ν G ≠ ⊤)
    {A : Field ℤ (Lie N)} {M : ℝ} (hA : ∀ e, ‖A e‖ ≤ M) (d : ℕ) :
    Summable fun x : Fin d → YMFlow.Lib.Taylor.Slot N =>
      G d x * ∏ i, inner ℝ (lieBasis N (x i).2) (A (x i).1) := by
  refine Summable.of_norm_bounded ((summable_coef hν hG d).mul_right (M ^ d)) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, |inner ℝ (lieBasis N (x i).2) (A (x i).1)| ≤ ∏ _i : Fin d, M := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [(lieBasis N).orthonormal.1, one_mul]
        exact hA _
    _ = M ^ d := by simp

theorem zeval_sub {P Q : ZPoly N} {D : ℕ} (hP : P.DegLE D) (hQ : Q.DegLE D) {ν : ℝ} (hν : 0 ≤ ν)
    (hPn : ZPoly.wnorm ν P ≠ ⊤) (hQn : ZPoly.wnorm ν Q ≠ ⊤) {A : Field ℤ (Lie N)} {M : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ M) : (P - Q).eval A = P.eval A - Q.eval A := by
  have hQ' : ((-1 : ℝ) • Q).DegLE D := fun d hd => by simp [hQ d hd]
  have hn' : ZPoly.wnorm ν ((-1 : ℝ) • Q) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hQn) (wnorm_smul_le ν _ Q)
  have h := eval_add_of P ((-1 : ℝ) • Q) A hP hQ' (summable_zeval hν hPn hA) (summable_zeval hν hn' hA)
  rw [eval_smul_LocalCoeff, neg_one_smul, ← sub_eq_add_neg, neg_one_mul, ← sub_eq_add_neg] at h
  exact h

/-- The value of `zres X P` reads the field on `X` only. -/
theorem eval_zres_congr (X : Finset (Link ℤ)) (P : ZPoly N) {A A' : Field ℤ (Lie N)}
    (hA : ∀ e ∈ X, A e = A' e) : (zres X P).eval A = (zres X P).eval A' := by
  unfold ZPoly.eval
  refine tsum_congr fun d => tsum_congr fun s => ?_
  simp only [zres]
  split_ifs with h
  · congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hA _ (h i)]
  · simp

/-- A tuple with a link outside the box of radius `R` has radius at least `R`. -/
theorem radius_of_not_box {R l : ℕ} (es : Fin l → Link ℤ) (h : ¬ ∀ i, es i ∈ boxLinks R) :
    (R : ℝ) ≤ tupleRadius es := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hb : ¬ HatLink 1 R (es i) := fun hh => hi (mem_boxLinks.2 (by
    refine ⟨fun α => ?_, fun α => ?_⟩
    · have := hh.1 α
      rw [_root_.abs_le]; push_cast at this
      constructor <;> simp <;> omega
    · have := hh.2 α
      rw [_root_.abs_le]; push_cast at this
      constructor <;> simp <;> omega))
  have h1 := radius_of_not_hat one_pos hb
  have h2 : pdist (es i).1 0 ≤ tupleRadius es :=
    Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

/-- A tuple with a link outside the cells of the cube of radius `R` has radius at least `R`. -/
theorem radius_of_not_hatLinks {b R l : ℕ} (hb : 0 < b) (es : Fin l → Link ℤ)
    (h : ¬ ∀ i, es i ∈ hatLinks b R) : (R : ℝ) ≤ tupleRadius es := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  have h1 := radius_of_not_hat hb fun hh => hi (mem_hatLinks.2 hh)
  have h2 : pdist (es i).1 0 ≤ tupleRadius es :=
    Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

/-- **The far links do not matter**: `|G(A) - G(A')| ≤ 2 C e^{-νR} (1 + M)^D`. -/
theorem zeval_box_diff {G : ZPoly N} {D : ℕ} (hd : G.DegLE D) (hS : G.IsSymm) {ν C : ℝ} (hν : 0 ≤ ν)
    (hC : 0 ≤ C) (hG : ZPoly.wnorm ν G ≤ ENNReal.ofReal C) {A A' : Field ℤ (Lie N)} {M : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ M) (hA' : ∀ e, ‖A' e‖ ≤ M) {R : ℕ} (hAA : ∀ e, InBox R e → A e = A' e) :
    |G.eval A - G.eval A'| ≤ 2 * (C * Real.exp (-(ν * R))) * (1 + M) ^ D := by
  set X := boxLinks R
  have hn : ZPoly.wnorm ν G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG
  have hz : ZPoly.wnorm ν (zres X G) ≠ ⊤ := ne_top_of_le_ne_top hn (wnorm_zres_le X G ν)
  have hT : ZPoly.wnorm 0 (G - zres X G) ≤ ENNReal.ofReal (C * Real.exp (-(ν * R))) := by
    refine (wnorm_sub_zres_le X G hν fun l es h => radius_of_not_box es h).trans ?_
    rw [sub_zero, mul_comm C, ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
  have hTd : (G - zres X G).DegLE D := fun l hl => by
    simp [hd l hl, zres_degLE X hd l hl]
  have hTs : (G - zres X G).IsSymm := fun l s σ => by
    simp only [Pi.sub_apply, hS l s σ, zres_symm X hS l s σ]
  have e1 := zeval_sub hd (zres_degLE X hd) hν hn hz hA
  have e2 := zeval_sub hd (zres_degLE X hd) hν hn hz hA'
  have e3 := eval_zres_congr X G (A := A) (A' := A') fun e he => hAA e (mem_boxLinks.1 he)
  have b1 := zeval_le hTd hTs le_rfl (by positivity) hT hA
  have b2 := zeval_le hTd hTs le_rfl (by positivity) hT hA'
  have e4 : G.eval A - G.eval A' = (G - zres X G).eval A - (G - zres X G).eval A' := by
    rw [e1, e2, e3]; ring
  rw [e4]
  refine (abs_sub _ _).trans ?_
  linarith

end YMFlow.M2.Proofs.BackstepM
