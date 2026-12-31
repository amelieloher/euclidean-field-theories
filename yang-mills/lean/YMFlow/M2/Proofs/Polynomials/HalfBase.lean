module

public import YMFlow.Lib.OneStep.PC1
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Poly.PC2
public import YMFlow.Lib.Poly.Poly04
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.M2.Proofs.Polynomials.Avg
public import YMFlow.Paper.Defs.S9
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import YMFlow.Lib.OneStep.PJ2

/-!
# Polynomials, helper: facts used by the induction (e.halfway)

* the field `A(U,V)` vanishes on `𝒯` for every `N` (for `N = 0` the Lie algebra is `0`);
* `|⟨g⟩(V)| ≤ M` if `|g| ≤ M` on the fields with `|A| ≤ 2(log β)^{2D+7}` vanishing on `𝒯` (the support of `χ`);
* `V ↦ ⟨g⟩(V)` is Borel for jointly Borel `g`;
* `0 < P(𝒰) < ∞`;
* `⟨f⟩_0 = E f(JB+Z,B)`;
* the gradient in a link is linear, and depends only on the slice.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ}

theorem lie_zero_eq (X : Lie 0) : X = 0 := by
  show (X : ↥(lieSub 0)) = (0 : ↥(lieSub 0))
  exact Subtype.ext (Subsingleton.elim _ _)

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- `A(U,V)` vanishes on `𝒯`, for every `N`. -/
theorem Afld_tree_all (hc : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (e : Link (Torus (F.side m))) (he : inTreeT K.b e) : S.Afld U V e = 0 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact lie_zero_eq _
  · exact YMFlow.Lib.OneStep.Afld_tree hN hc S U V e he

/-- **The support of `χ`**: `|⟨g⟩(V)| ≤ M` if `|g(A, B(V))| ≤ M` at the fields `A` which vanish on `𝒯` with
`|A| ≤ 2(log β)^{2D+7}`. -/
theorem abs_avg_le (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (hL : 0 < Real.log (F.βs m)) (V : Field (Torus (F.side (m + 1))) (SU N))
    {g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hg : ∀ A : Field (Torus (F.side m)) (Lie N), (∀ e, inTreeT K.b e → A e = 0) →
      (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) → |g A (S.Bfld V)| ≤ M) :
    |S.avg g V| ≤ M := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  unfold EventSetting.avg
  have h : ∀ p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)),
      ‖S.chi p.1 V • g (S.Afld p.1 V) (S.Bfld V)‖ ≤ M := by
    intro p
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (YMFlow.Lib.OneStep.chi_nonneg S hχ _ _),
      Real.norm_eq_abs]
    by_cases h0 : S.chi p.1 V = 0
    · rw [h0, zero_mul]
      exact hM0
    · have hA := hg (S.Afld p.1 V) (fun e he => Afld_tree_all hc S p.1 V e he)
        (fun e => (YMFlow.Lib.Graphs.norm_Afld_lt S hχ hL p.1 V h0 e).le)
      calc S.chi p.1 V * |g (S.Afld p.1 V) (S.Bfld V)| ≤ 1 * M :=
            mul_le_mul (YMFlow.Lib.OneStep.chi_le_one S hχ _ _) hA (abs_nonneg _) zero_le_one
        _ = M := one_mul M
  have := norm_integral_le_of_norm_le_const (μ := F.condLaw m hm1 V) (Filter.Eventually.of_forall h)
  rw [Real.norm_eq_abs] at this
  simpa using this

/-- **`V ↦ ⟨g⟩(V)` is Borel** for `g` jointly Borel. -/
theorem measurable_avg (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    {g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ}
    (hg : Measurable (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      g x.1 x.2)) :
    Measurable (fun V => S.avg g V) := by
  have hA : Measurable (fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => S.Afld q.1.1 q.2) :=
    (YMFlow.Lib.Misc.measurable_Afld_joint hc S).comp
      (f := fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => (q.1.1, q.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hχm : Measurable (fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => S.chi q.1.1 q.2) :=
    (YMFlow.Lib.Misc.measurable_chi_joint hc hχ.1.continuous S).comp
      (f := fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => (q.1.1, q.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hB : Measurable (fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => S.Bfld q.2) :=
    (YMFlow.Lib.Misc.measurable_Bfld hc S).comp measurable_snd
  have hj : Measurable (fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      S.chi q.1.1 q.2 • g (S.Afld q.1.1 q.2) (S.Bfld q.2)) :=
    hχm.smul (hg.comp (f := fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      (S.Afld q.1.1 q.2, S.Bfld q.2)) (hA.prodMk hB))
  exact YMFlow.Lib.Misc.measurable_integral_condLaw F m hm1 _ hj

/-- `‖g‖_{p,𝒰} ≤ M` from `|g| ≤ M` on `𝒰`. -/
theorem normPU_le (S : EventSetting F m hm1 c₁ χ₀ D) {p : ℝ} (hp : 1 ≤ p)
    {g : Field (Torus (F.side (m + 1))) (SU N) → ℝ} {M : ℝ} (hb : ∀ V ∈ S.𝒰, |g V| ≤ M) :
    normPU (F.law (m + 1) hm1) S.𝒰 p g ≤ ENNReal.ofReal M :=
  Lib.OneStep.normPU_le_of_bound (by linarith) S.𝒰_meas (YMFlow.Lib.Misc.law_ne_zero S) (YMFlow.Lib.Misc.law_ne_top S) hb

variable {Lc Lf : ℕ+}

/-- `⟨f⟩_0 = E f(JB+Z,B)`. -/
theorem formalAvgT_zero (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N)) :
    formalAvgT Γ J Y f 0 B = gaussExpT (N := N) Γ (fun Z => f (applyJT J B + Z) B) := by
  rw [formalAvgT]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  unfold formalNum
  rw [Finset.sum_range_one, YMFlow.Lib.Series.sumCompositions_eq_sumCompR]
  unfold YMFlow.Lib.Series.sumCompR
  simp

/-! ## The gradient in a link -/

theorem coordGrad_congr {G G' : Field (Torus Lf) (Lie N) → ℝ} (A : Field (Torus Lf) (Lie N))
    (e : Link (Torus Lf)) (h : ∀ X : Lie N, G (A + atLink e X) = G' (A + atLink e X)) :
    coordGrad G A e = coordGrad G' A e := by
  unfold coordGrad
  simp_rw [h]

theorem coordGrad_add {G G' : Field (Torus Lf) (Lie N) → ℝ} (A : Field (Torus Lf) (Lie N))
    (e : Link (Torus Lf)) (hG : DifferentiableAt ℝ (fun X : Lie N => G (A + atLink e X)) 0)
    (hG' : DifferentiableAt ℝ (fun X : Lie N => G' (A + atLink e X)) 0) :
    coordGrad (fun A' => G A' + G' A') A e = coordGrad G A e + coordGrad G' A e := by
  unfold coordGrad
  rw [← map_add]
  congr 1
  exact fderiv_add hG hG'

theorem coordGrad_const_mul {G : Field (Torus Lf) (Lie N) → ℝ} (a : ℝ) (A : Field (Torus Lf) (Lie N))
    (e : Link (Torus Lf)) (hG : DifferentiableAt ℝ (fun X : Lie N => G (A + atLink e X)) 0) :
    coordGrad (fun A' => a * G A') A e = a • coordGrad G A e := by
  unfold coordGrad
  rw [← map_smul]
  congr 1
  exact fderiv_const_mul hG a

theorem coordGrad_sum {ι : Type} (s : Finset ι) {G : ι → Field (Torus Lf) (Lie N) → ℝ}
    (A : Field (Torus Lf) (Lie N)) (e : Link (Torus Lf))
    (hG : ∀ i ∈ s, DifferentiableAt ℝ (fun X : Lie N => G i (A + atLink e X)) 0) :
    coordGrad (fun A' => ∑ i ∈ s, G i A') A e = ∑ i ∈ s, coordGrad (G i) A e := by
  unfold coordGrad
  rw [← map_sum]
  congr 1
  exact fderiv_fun_sum hG

end YMFlow.M2.Proofs.Polynomials
