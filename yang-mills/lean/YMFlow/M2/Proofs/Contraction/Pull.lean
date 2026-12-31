module
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M1.Defs.Forms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Series.Series07

/-!
# t.contraction (copied from M2 Proofs/ThirdStep, l.thirdstep): the pullback `J_m^*` of coefficient functions ((e.pullback), x.pullback)

`pullC J d (E) = Σ_{e'} Π_s J(e'_s, E_s) d(e')`. The form `formOf d` (a finite sum of products of inner
products with the basis) has the values of `d` on the tuples of basis vectors, which are all that the row
norm reads. So x.pullback, stated for forms, bounds the row norms of `pullC J d`: where the right side of
(e.pullback) is finite its third conjunct makes `formPullK` the series `pullC` on the basis tuples.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ}

variable {ε : ℝ} {K : Construction N ε}

/-- (e.pullback) for coefficient functions of degree 2. -/
theorem pull_le (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K) {D : ℝ} (hD : 0 ≤ D) {CJ : ℝ}
    (hJ0 : ∀ m f e, |Jseq K.params m f e| ≤ CJ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (d : (Fin 2 → Link ℤ) → (Fin 2 → Lie N) → ℝ) (e : Link ℤ),
      coefRowNorm (l' := 1) (Lib.OneStep.pullC (Jseq K.params m) d) e D ≤
        ENNReal.ofReal C * ∑' f : Link ℤ,
          ENNReal.ofReal (|Jseq K.params m f e| * (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) *
            coefRowNorm (l' := 1) d f D := by
  obtain ⟨C, hC, h⟩ := hP D hD 1 (by norm_num)
  refine ⟨C, hC, fun m d e => ?_⟩
  obtain ⟨h1, -, -⟩ := h m (Lib.OneStep.formOf d) e
  have hrw : ∀ f, (Lib.OneStep.formOf d).rowNorm f D = coefRowNorm (l' := 1) d f D := fun f => Lib.OneStep.rowNorm_formOf d f D
  simp only [hrw] at h1
  by_cases hS : (∑' f : Link ℤ,
      ENNReal.ofReal (|Jseq K.params m f e| * (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) *
        coefRowNorm (l' := 1) d f D) = ⊤
  · rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    exact le_top
  have hs : ∀ es : Fin 1 → Link ℤ, Summable fun fs : Fin 2 → Link ℤ =>
      (∏ s, Jseq K.params m (fs s) ((Fin.cons e es : Fin 2 → Link ℤ) s)) • Lib.OneStep.formOf d fs := fun es =>
    Lib.OneStep.summable_pull_family _ d _ (Lib.Gaussian.summable_coef d _ (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hS)
      (Lib.Misc.abs_le (hJ0 m) K.b hD d e es)))
  have heq : ∀ es : Fin 1 → Link ℤ,
      coordDerivMax (Lib.OneStep.pullC (Jseq K.params m) d (Fin.cons e es : Fin 2 → Link ℤ)) =
        coordDerivMax (fun Xs => formPullK (Jseq K.params m) (Lib.OneStep.formOf d)
          (Fin.cons e es : Fin 2 → Link ℤ) Xs) := fun es =>
    Lib.Gaussian.coordDerivMax_congr fun β => (Lib.OneStep.formPullK_bas _ d _ (hs es) β).symm
  have h2 : coefRowNorm (l' := 1) (Lib.OneStep.pullC (Jseq K.params m) d) e D =
      (formPullK (Jseq K.params m) (Lib.OneStep.formOf d)).rowNorm e D := by
    unfold coefRowNorm Form.rowNorm
    exact tsum_congr fun es => by rw [heq es]
  exact h2.trans_le h1

/-- The sup form: `‖J^*d‖_{e,D} ≤ C sup_f ‖d‖_{f,D}`. -/
theorem pull_le_sup (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K) {D : ℝ} (hD : 0 ≤ D) {c CJ : ℝ}
    (hc : 0 < c) (hCJ : 0 ≤ CJ) (hJ : ∀ m, Lib.Resolvent.KDecay (Jseq K.params m) K.b c CJ)
    (hJ0 : ∀ m f e, |Jseq K.params m f e| ≤ CJ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (d : (Fin 2 → Link ℤ) → (Fin 2 → Lie N) → ℝ) (e : Link ℤ),
      coefRowNorm (l' := 1) (Lib.OneStep.pullC (Jseq K.params m) d) e D ≤
        ENNReal.ofReal C * ⨆ f : Link ℤ, coefRowNorm (l' := 1) d f D := by
  obtain ⟨C, hC, h⟩ := pull_le hP hD hJ0
  refine ⟨C * (Lib.Series.bigB c CJ D).toReal, by positivity, fun m d e => (h m d e).trans ?_⟩
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal (Lib.Series.bigB_ne_top hc _ _), mul_assoc]
  refine mul_le_mul_right ?_ _
  calc ∑' f : Link ℤ, ENNReal.ofReal (|Jseq K.params m f e| *
        (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) * coefRowNorm (l' := 1) d f D
      ≤ ∑' f : Link ℤ, ENNReal.ofReal (|Jseq K.params m f e| *
        (1 + 2 * (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) * ⨆ f : Link ℤ, coefRowNorm (l' := 1) d f D :=
        ENNReal.tsum_le_tsum fun f => mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by
            linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (pdist f.1 (coarseZ K.b e.1) : ℝ))]) hD)
            (abs_nonneg _)))
          (le_iSup (fun f => coefRowNorm (l' := 1) d f D) f)
    _ = (∑' f : Link ℤ, ENNReal.ofReal (|Jseq K.params m f e| *
        (1 + 2 * (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D)) * ⨆ f : Link ℤ, coefRowNorm (l' := 1) d f D :=
        ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul_left (Lib.Series.col_le hc hCJ (hJ m) e) _

end YMFlow.M2.Proofs.Contraction
