module

public import YMFlow.M2.Proofs.HSEquation.Alg
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc16
import YMFlow.Lib.Poly.PC2
import YMFlow.Lib.SUChart.SUChart04

/-!
# HSEquation, helper: pointwise bounds at the fields of the ball

At a field `A` which vanishes on the tree, with `|f_{[e]}| ≤ F_e`, `|∂_{e'}f_{[e]}| ≤ F_e`, `|G| ≤ G₀`,
`|∂_{e'}G| ≤ G₀`, `|∂_{e'}P| ≤ M_P`, `|A_e|, |B_f| ≤ ρ` and the row sums `Σ_{e'}|Γ(e,e')| ≤ C_Γ`,
`Σ_f |J(e,f)| ≤ C_J`: `|h_{e,a}| ≤ G₀F_e`, `|∂_{e'}h_{e,a}| ≤ 2G₀F_e`, `|v_{e,a}| ≤ G₀F_e K` and
`|w_e| ≤ dim · G₀F_e K` with `K = ρ(1 + C_J) + C_Γ(2 + M_P)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open YMFlow

variable {N : ℕ} {b : ℕ} {Lf Lc : ℕ+}

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {f G P : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}

theorem abs_hfun_le {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)}
    (hA : ∀ e, inTreeT b e → A e = 0) (e : Link (Torus Lf)) (a : LieIdx N) {G₀ Fe : ℝ}
    (hG0 : |G A B| ≤ G₀) (hF0 : ‖fBracket Γ J f e A B‖ ≤ Fe) :
    |hfun b Γ J f G e a A B| ≤ G₀ * Fe := by
  simp only [hfun, Lib.Graphs.zeroTree_eq_self hA, abs_mul]
  exact mul_le_mul hG0 ((Lib.Misc.abs_inner_basis_le a _).trans hF0) (abs_nonneg _)
    ((abs_nonneg _).trans hG0)

theorem norm_coordGrad_hfun_le {A : Field (Torus Lf) (Lie N)} (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT b e → A e = 0) {e e' : Link (Torus Lf)} (he' : ¬ inTreeT b e') (a : LieIdx N)
    (hG : ContDiff ℝ 1 fun A => G (zeroTree b A) B)
    (hf : ContDiff ℝ 1 fun A => fBracket Γ J f e (zeroTree b A) B) {G₀ Fe : ℝ}
    (hG0 : |G A B| ≤ G₀) (hG1 : ‖coordGrad (fun A' => G A' B) A e'‖ ≤ G₀)
    (hF0 : ‖fBracket Γ J f e A B‖ ≤ Fe)
    (hF1 : ‖fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e' X) B) 0‖ ≤ Fe) :
    ‖coordGrad (fun A' => hfun b Γ J f G e a A' B) A e'‖ ≤ 2 * G₀ * Fe := by
  have hG₀ : 0 ≤ G₀ := (abs_nonneg _).trans hG0
  have hFe : 0 ≤ Fe := (norm_nonneg _).trans hF0
  refine Lib.Misc.norm_le_of_inner_le (by positivity) fun Y => ?_
  rw [inner_coordGrad_hfun B hA he' a hG hf Y]
  have t1 : G A B * inner ℝ (lieBasis N a) (fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e' X) B) 0 Y)
      ≤ G₀ * (Fe * ‖Y‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul hG0 ((Lib.Misc.abs_inner_basis_le a _).trans ?_) (abs_nonneg _) hG₀
    exact ((fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e' X) B) 0).le_opNorm Y).trans
      (mul_le_mul_of_nonneg_right hF1 (norm_nonneg _))
  have t2 : inner ℝ (lieBasis N a) (fBracket Γ J f e A B) * inner ℝ (coordGrad (fun A' => G A' B) A e') Y
      ≤ Fe * (G₀ * ‖Y‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul ((Lib.Misc.abs_inner_basis_le a _).trans hF0) ?_ (abs_nonneg _) hFe
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hG1 (norm_nonneg _))
  nlinarith [norm_nonneg Y]

/-- **The bound of `v_{e,a}`.** -/
theorem norm_vfun_le {A : Field (Torus Lf) (Lie N)} (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT b e → A e = 0) (e : Link (Torus Lf)) (a : LieIdx N)
    (hG : ContDiff ℝ 1 fun A => G (zeroTree b A) B)
    (hf : ContDiff ℝ 1 fun A => fBracket Γ J f e (zeroTree b A) B) {G₀ Fe ρ CΓ CJ MP : ℝ}
    (hρ : 0 ≤ ρ) (hMP : 0 ≤ MP) (hAρ : ∀ e, ‖A e‖ ≤ ρ) (hBρ : ∀ f, ‖B f‖ ≤ ρ)
    (hG0 : |G A B| ≤ G₀) (hG1 : ∀ e' : FreeT b Lf, ‖coordGrad (fun A' => G A' B) A e'.1‖ ≤ G₀)
    (hF0 : ‖fBracket Γ J f e A B‖ ≤ Fe)
    (hF1 : ∀ e' : FreeT b Lf, ‖fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e'.1 X) B) 0‖ ≤ Fe)
    (hP : ∀ e' : FreeT b Lf, ‖coordGrad (fun A' => P A' B) A e'.1‖ ≤ MP)
    (hΓs : ∑ e' : FreeT b Lf, |Γ e e'.1| ≤ CΓ) (hJs : ∑ f, |J e f| ≤ CJ) :
    ‖vfun b Γ J f G P e a A B‖ ≤ G₀ * Fe * (ρ * (1 + CJ) + CΓ * (2 + MP)) := by
  have hG₀ : 0 ≤ G₀ := (abs_nonneg _).trans hG0
  have hFe : 0 ≤ Fe := (norm_nonneg _).trans hF0
  have hh := abs_hfun_le (a := a) hA e hG0 hF0
  have hCJ : 0 ≤ CJ := (Finset.sum_nonneg fun f _ => abs_nonneg (J e f)).trans hJs
  have hAJ : ‖A e - applyJT J B e‖ ≤ ρ * (1 + CJ) := by
    refine (norm_sub_le _ _).trans ?_
    have := Lib.Poly.norm_applyJT_le J B hρ hBρ e hJs
    linarith [hAρ e]
  have hterm : ∀ e' : FreeT b Lf, ‖Γ e e'.1 • (coordGrad (fun A' => hfun b Γ J f G e a A' B) A e'.1 -
      hfun b Γ J f G e a A B • coordGrad (fun A' => P A' B) A e'.1)‖ ≤
      |Γ e e'.1| * (G₀ * Fe * (2 + MP)) := fun e' => by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_coordGrad_hfun_le B hA e'.2 a hG hf hG0 (hG1 e') hF0 (hF1 e')
    have h2 : ‖hfun b Γ J f G e a A B • coordGrad (fun A' => P A' B) A e'.1‖ ≤ G₀ * Fe * MP := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hh (hP e') (norm_nonneg _) (by positivity)
    nlinarith
  unfold vfun
  refine (norm_sub_le _ _).trans ?_
  have hs : ‖∑ e' : FreeT b Lf, Γ e e'.1 • (coordGrad (fun A' => hfun b Γ J f G e a A' B) A e'.1 -
      hfun b Γ J f G e a A B • coordGrad (fun A' => P A' B) A e'.1)‖ ≤ CΓ * (G₀ * Fe * (2 + MP)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e' _ => hterm e').trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hΓs (by positivity)
  have h1 : ‖hfun b Γ J f G e a A B • (A e - applyJT J B e)‖ ≤ G₀ * Fe * (ρ * (1 + CJ)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hh hAJ (norm_nonneg _) (by positivity)
  nlinarith

/-- **The bound of `w_e`.** -/
theorem abs_wfun_le {A : Field (Torus Lf) (Lie N)} (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT b e → A e = 0) (e : Link (Torus Lf))
    (hG : ContDiff ℝ 1 fun A => G (zeroTree b A) B)
    (hf : ContDiff ℝ 1 fun A => fBracket Γ J f e (zeroTree b A) B) {G₀ Fe ρ CΓ CJ MP : ℝ}
    (hρ : 0 ≤ ρ) (hMP : 0 ≤ MP) (hAρ : ∀ e, ‖A e‖ ≤ ρ) (hBρ : ∀ f, ‖B f‖ ≤ ρ)
    (hG0 : |G A B| ≤ G₀) (hG1 : ∀ e' : FreeT b Lf, ‖coordGrad (fun A' => G A' B) A e'.1‖ ≤ G₀)
    (hF0 : ‖fBracket Γ J f e A B‖ ≤ Fe)
    (hF1 : ∀ e' : FreeT b Lf, ‖fderiv ℝ (fun X => fBracket Γ J f e (A + atLink e'.1 X) B) 0‖ ≤ Fe)
    (hP : ∀ e' : FreeT b Lf, ‖coordGrad (fun A' => P A' B) A e'.1‖ ≤ MP)
    (hΓs : ∑ e' : FreeT b Lf, |Γ e e'.1| ≤ CΓ) (hJs : ∑ f, |J e f| ≤ CJ) :
    |wfun b Γ J f G P e A B| ≤
      Fintype.card (LieIdx N) * (G₀ * Fe * (ρ * (1 + CJ) + CΓ * (2 + MP))) := by
  unfold wfun
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |inner ℝ (lieBasis N a) (vfun b Γ J f G P e a A B)|
      ≤ ∑ _a : LieIdx N, G₀ * Fe * (ρ * (1 + CJ) + CΓ * (2 + MP)) :=
        Finset.sum_le_sum fun a _ => (Lib.Misc.abs_inner_basis_le a _).trans
          (norm_vfun_le B hA e a hG hf hρ hMP hAρ hBρ hG0 hG1 hF0 hF1 hP hΓs hJs)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The bound of `f - E` through (e.interpolation).** -/
theorem abs_interp_le {A : Field (Torus Lf) (Lie N)} (B : Field (Torus Lc) (Lie N))
    {Fe : Link (Torus Lf) → ℝ} {ρ CΓ CJ : ℝ} (hρ : 0 ≤ ρ) (hAρ : ∀ e, ‖A e‖ ≤ ρ) (hBρ : ∀ f, ‖B f‖ ≤ ρ)
    (hF0 : ∀ e : FreeT b Lf, ‖fBracket Γ J f e.1 A B‖ ≤ Fe e.1)
    (hF1 : ∀ e e' : FreeT b Lf, ‖fderiv ℝ (fun X => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0‖ ≤ Fe e.1)
    (hΓs : ∀ e : FreeT b Lf, ∑ e' : FreeT b Lf, |Γ e.1 e'.1| ≤ CΓ) (hJs : ∀ e, ∑ f, |J e f| ≤ CJ) :
    |(∑ e : FreeT b Lf, inner ℝ ((A - applyJT J B) e.1) (fBracket Γ J f e.1 A B)) -
        ∑ e : FreeT b Lf, ∑ e' : FreeT b Lf, Γ e.1 e'.1 *
          ∑ a, inner ℝ (lieBasis N a)
            (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a))| ≤
      (∑ e : FreeT b Lf, Fe e.1) * (ρ * (1 + CJ) + CΓ * Fintype.card (LieIdx N)) := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have hFe : 0 ≤ Fe e.1 := (norm_nonneg _).trans (hF0 e)
  refine (abs_sub _ _).trans ?_
  have hCJ : 0 ≤ CJ := (Finset.sum_nonneg fun f _ => abs_nonneg (J e.1 f)).trans (hJs e.1)
  have h1 : |inner ℝ ((A - applyJT J B) e.1) (fBracket Γ J f e.1 A B)| ≤ ρ * (1 + CJ) * Fe e.1 := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ (hF0 e) (norm_nonneg _) (by positivity))
    refine (norm_sub_le _ _).trans ?_
    have := Lib.Poly.norm_applyJT_le J B hρ hBρ e.1 (hJs e.1)
    linarith [hAρ e.1]
  have hdiv : ∀ e' : FreeT b Lf, |∑ a, inner ℝ (lieBasis N a)
      (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a))| ≤
        Fintype.card (LieIdx N) * Fe e.1 := fun e' => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |inner ℝ (lieBasis N a)
          (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a))|
        ≤ ∑ _a : LieIdx N, Fe e.1 := Finset.sum_le_sum fun a _ => by
          refine (Lib.Misc.abs_inner_basis_le a _).trans ?_
          refine ((fderiv ℝ _ 0).le_opNorm _).trans ?_
          rw [Lib.SUChart.norm_lieBasis, mul_one]
          exact hF1 e e'
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : |∑ e' : FreeT b Lf, Γ e.1 e'.1 * ∑ a, inner ℝ (lieBasis N a)
      (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a))| ≤
        CΓ * (Fintype.card (LieIdx N) * Fe e.1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e' : FreeT b Lf, |Γ e.1 e'.1 * ∑ a, inner ℝ (lieBasis N a)
          (fderiv ℝ (fun X : Lie N => fBracket Γ J f e.1 (A + atLink e'.1 X) B) 0 (lieBasis N a))|
        ≤ ∑ e' : FreeT b Lf, |Γ e.1 e'.1| * (Fintype.card (LieIdx N) * Fe e.1) :=
          Finset.sum_le_sum fun e' _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiv e') (abs_nonneg _)
      _ = (∑ e' : FreeT b Lf, |Γ e.1 e'.1|) * (Fintype.card (LieIdx N) * Fe e.1) := by
          rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hΓs e) (by positivity)
  nlinarith

end YMFlow.M2.Proofs.HSEquation
