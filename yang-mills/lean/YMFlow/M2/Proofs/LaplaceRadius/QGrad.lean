module
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Paper.Defs.Formal
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Torus.Torus04

/-!
# The first derivative at the flat field of the likelihood part

`H_i ≥ 0 = H_i(0)`, so `DH_i(0) = 0` and `|DH_i(w)| ≤ M|w|` on the ball; hence
`|Dχ_B(0) A| ≤ |Λ_c| M |B| |A|`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceRadius

variable {N : ℕ} {ε : ℝ}

theorem fderiv_Hq_zero (K : Construction N ε) (i : Dir) : fderiv ℝ (Lib.Torus.Hq K i) 0 = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun w => by
    rw [Lib.Torus.Hq_zero]; exact Lib.Torus.Hq_nonneg K i w)

variable {K : Construction N ε} {r M : ℝ}

theorem norm_fderiv_Hq_le (hH : Lib.Torus.HqBound K r M) (i : Dir) {w : Lib.Taylor.Cc K × Lie N}
    (hw : w ∈ Metric.ball (0 : Lib.Taylor.Cc K × Lie N) r) : ‖fderiv ℝ (Lib.Torus.Hq K i) w‖ ≤ M * ‖w‖ := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hw
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (Lib.Torus.Hq K i))
    (s := Metric.ball (0 : Lib.Taylor.Cc K × Lie N) r) (C := M)
    (fun x hx => ((hH i x hx).1.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num))
    (fun x hx => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (hH i x hx).2 2 (by norm_num))
    (convex_ball 0 r) (Metric.mem_ball_self hr) hw
  rwa [fderiv_Hq_zero, sub_zero, sub_zero] at h

/-- `Dχ_B(0)` exists and `|Dχ_B(0) A| ≤ |Λ_c| M |B| |A|`. -/
theorem chiQ_grad (hH : Lib.Torus.HqBound K r M) {Lc Lf : ℕ+} (B : Field (Torus Lc) (Lie N))
    (hB : ‖B‖ < r) :
    ∃ L : Field (Torus Lf) (Lie N) →L[ℝ] ℝ, HasFDerivAt (Lib.Torus.chiQ K B) L 0 ∧
      ∀ A, |L A| ≤ Fintype.card (Link (Torus Lc)) * M * ‖B‖ * ‖A‖ := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg B) hB
  have hw : ∀ f : Link (Torus Lc), ((0 : Lib.Taylor.Cc K), B f) ∈ Metric.ball (0 : Lib.Taylor.Cc K × Lie N) r :=
    fun f => Lib.Torus.norm_pair_lt (by simpa using hr) ((norm_le_pi_norm B f).trans_lt hB)
  have hM : 0 ≤ M := by
    have := (hH (0 : Dir) 0 (Metric.mem_ball_self hr)).2 0 (Nat.zero_le _)
    exact (norm_nonneg _).trans this
  refine ⟨∑ f, (fderiv ℝ (Lib.Torus.Hq K f.2) (0, B f)).comp ((Lib.Torus.piQ K f).prod 0), ?_, fun A => ?_⟩
  · rw [Lib.Torus.chiQ_eq]
    refine HasFDerivAt.fun_sum fun f _ => ?_
    have h1 : HasFDerivAt (fun A : Field (Torus Lf) (Lie N) => (Lib.Torus.piQ K f A, B f))
        ((Lib.Torus.piQ K f).prod 0) 0 :=
      (Lib.Torus.piQ K f).hasFDerivAt.prodMk (hasFDerivAt_const (B f) 0)
    have h2 : HasFDerivAt (Lib.Torus.Hq K f.2) (fderiv ℝ (Lib.Torus.Hq K f.2) (0, B f))
        ((fun A : Field (Torus Lf) (Lie N) => (Lib.Torus.piQ K f A, B f)) 0) := by
      simp only [map_zero]
      exact ((hH f.2 _ (hw f)).1.differentiableAt (by norm_num)).hasFDerivAt
    exact h2.comp (0 : Field (Torus Lf) (Lie N)) h1
  · rw [sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ f : Link (Torus Lc),
        |((fderiv ℝ (Lib.Torus.Hq K f.2) (0, B f)).comp
          ((Lib.Torus.piQ K f).prod (0 : Field (Torus Lf) (Lie N) →L[ℝ] Lie N))) A| ≤ M * ‖B‖ * ‖A‖ := by
      intro f
      rw [ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
      refine ((fderiv ℝ (Lib.Torus.Hq K f.2) (0, B f)).le_opNorm _).trans ?_
      have hp : ‖((Lib.Torus.piQ K f).prod (0 : Field (Torus Lf) (Lie N) →L[ℝ] Lie N)) A‖ ≤ ‖A‖ := by
        rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
        exact max_le (Lib.Torus.norm_piQ_apply_le K f A) (by simp)
      have hb : ‖(((0 : Lib.Taylor.Cc K), B f) : Lib.Taylor.Cc K × Lie N)‖ ≤ ‖B‖ := by
        rw [Prod.norm_def]
        exact max_le (by simp) (norm_le_pi_norm B f)
      have h1 := norm_fderiv_Hq_le hH f.2 (hw f)
      calc ‖fderiv ℝ (Lib.Torus.Hq K f.2) (0, B f)‖ *
            ‖((Lib.Torus.piQ K f).prod (0 : Field (Torus Lf) (Lie N) →L[ℝ] Lie N)) A‖
          ≤ (M * ‖B‖) * ‖A‖ := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hb hM)) hp
            (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
        _ = M * ‖B‖ * ‖A‖ := by ring
    calc ∑ f : Link (Torus Lc), |_| ≤ ∑ _f : Link (Torus Lc), M * ‖B‖ * ‖A‖ :=
          Finset.sum_le_sum fun f _ => hterm f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end YMFlow.M2.Proofs.LaplaceRadius
