module

public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Paper.Defs.HS
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# c.matrix, helper: the chain rule for second derivatives, Schur's test, the norm of a block
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.CgmMatrix

open YMFlow Filter Topology

section Chain

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `D²(g ∘ f)(x)[B, B] = D²g(f x)[f'B, f'B] + Dg(f x)[D²f(x)[B, B]]`. -/
theorem hess_comp {g : F → G} {f : E → F} {x : E} (hg : ContDiffAt ℝ 2 g (f x))
    (hf : ContDiffAt ℝ 2 f x) (B : E) :
    iteratedFDeriv ℝ 2 (g ∘ f) x ![B, B] =
      iteratedFDeriv ℝ 2 g (f x) ![fderiv ℝ f x B, fderiv ℝ f x B] +
        fderiv ℝ g (f x) (iteratedFDeriv ℝ 2 f x ![B, B]) := by
  have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) (f x) := hg.fderiv_right (by norm_num)
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hgf : HasFDerivAt (fun y => fderiv ℝ g (f y))
      ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x)) x :=
    (hg1.differentiableAt (by norm_num)).hasFDerivAt.comp x (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hf1.differentiableAt (by norm_num)).hasFDerivAt
  have hev : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
    have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g (f y) :=
      hf.continuousAt.eventually (hg.eventually (by simp))
    filter_upwards [h1, h2] with y hy1 hy2
    exact fderiv_comp y (hy2.differentiableAt (by norm_num)) (hy1.differentiableAt (by norm_num))
  have key := hgf.clm_comp hff
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hev.fderiv_eq, key.fderiv]
  simp [add_comm]

/-- The second derivative of a continuous linear map vanishes. -/
theorem hess_clm (T : E →L[ℝ] F) (x : E) (m : Fin 2 → E) : iteratedFDeriv ℝ 2 (⇑T) x m = 0 := by
  rw [iteratedFDeriv_two_apply]
  have : fderiv ℝ (⇑T) = fun _ => T := funext fun y => T.fderiv
  rw [this]; simp

end Chain

variable {N : ℕ} {L : ℕ+}

/-- **Schur's test** for a symmetric form on the fields of a torus, at two fields which are bounded by
multiples of the same `x`. -/
theorem schur_form {T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Field (Torus L) (Lie N)) ℝ}
    (hs : ∀ B C, T ![B, C] = T ![C, B]) {g : Link (Torus L) → Link (Torus L) → ℝ}
    (h0 : ∀ e f, 0 ≤ g e f)
    (hg : ∀ e f (X Y : Lie N), |T ![atLink e X, atLink f Y]| ≤ g e f * (‖X‖ * ‖Y‖)) {S : ℝ}
    (hS : ∀ e, ∑ f, g e f ≤ S) {x : Link (Torus L) → ℝ} (hx : ∀ e, 0 ≤ x e) {k₁ k₂ : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) {B C : Field (Torus L) (Lie N)} (hB : ∀ e, ‖B e‖ ≤ k₁ * x e)
    (hC : ∀ e, ‖C e‖ ≤ k₂ * x e) : |T ![B, C]| ≤ k₁ * k₂ * S * ∑ e, x e ^ 2 := by
  classical
  have hmin := YMFlow.Lib.Resolvent.schur_fin (g := fun e f => min (g e f) (g f e))
    (fun e f => le_min (h0 e f) (h0 f e)) (fun e f => min_comm _ _) (S := S)
    (fun e => (Finset.sum_le_sum fun f _ => min_le_left _ _).trans (hS e)) x
  conv_lhs => rw [YMFlow.Lib.Misc.field_eq_sum_atLink B, YMFlow.Lib.Misc.field_eq_sum_atLink C]
  rw [YMFlow.Lib.OneStep.map_sum_two]
  have hterm : ∀ e f, |T ![atLink e (B e), atLink f (C f)]| ≤
      k₁ * k₂ * (min (g e f) (g f e) * (x e * x f)) := by
    intro e f
    have hBC : ‖B e‖ * ‖C f‖ ≤ (k₁ * x e) * (k₂ * x f) :=
      mul_le_mul (hB e) (hC f) (norm_nonneg _) (mul_nonneg hk₁ (hx e))
    have h1 := (hg e f (B e) (C f)).trans (mul_le_mul_of_nonneg_left hBC (h0 e f))
    have h2 := hg f e (C f) (B e)
    rw [← hs, mul_comm ‖C f‖] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left hBC (h0 f e))
    have h4 : |T ![atLink e (B e), atLink f (C f)]| ≤
        min (g e f) (g f e) * ((k₁ * x e) * (k₂ * x f)) := by
      rcases min_choice (g e f) (g f e) with h | h <;> rw [h] <;> assumption
    exact h4.trans (le_of_eq (by ring))
  calc |∑ e, ∑ f, T ![atLink e (B e), atLink f (C f)]|
      ≤ ∑ e, ∑ f, k₁ * k₂ * (min (g e f) (g f e) * (x e * x f)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => hterm e f))
    _ = k₁ * k₂ * ∑ e, ∑ f, min (g e f) (g f e) * (x e * x f) := by simp only [Finset.mul_sum]
    _ ≤ k₁ * k₂ * (S * ∑ e, x e ^ 2) := mul_le_mul_of_nonneg_left hmin (mul_nonneg hk₁ hk₂)
    _ = _ := by ring

/-- The second derivative of a `C²` function is symmetric. -/
theorem hess_symm {G : Field (Torus L) (Lie N) → ℝ} {A : Field (Torus L) (Lie N)}
    (hG : ContDiffAt ℝ 2 G A) (B C : Field (Torus L) (Lie N)) :
    iteratedFDeriv ℝ 2 G A ![B, C] = iteratedFDeriv ℝ 2 G A ![C, B] :=
  ((hG.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons (v := C) (w := B)).symm

end YMFlow.M456.Proofs.CgmMatrix
