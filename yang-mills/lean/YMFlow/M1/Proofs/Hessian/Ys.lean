module

public import YMFlow.M1.Proofs.Hessian.Bridge2
public import YMFlow.M1.Statements.Compare

/-!
# Hessian, helper: the scores `L_i`, `L_{12}` in terms of `Phi1`, `Phi2`

`Y^s(A, B') = c(A) + α Σ_f ρ(exp(sB'_f) Q_f(exp(sA))⁻¹)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}

theorem Ys_slice (H : HaarChart N) (s : ℝ) (A : Field (Torus (F.side m)) (Lie N)) :
    ∃ c : ℝ, ∀ (B : Field (Torus (F.side (m + 1))) (Lie N))
      (e : Fin 2 → Link (Torus (F.side (m + 1)))) (X : Fin 2 → Lie N) (t : Fin 2 → ℝ),
      F.Ys m hm1 H s A (B + ∑ i, t i • atLink (e i) (X i)) =
        c + s⁻¹ ^ 2 * Gs (tauq N s (F.Qf m hm1 (expField (s • A)))) B e X t := by
  refine ⟨s⁻¹ ^ 2 * F.Wt m hm1.prev (expField (s • A)) -
    ∑ e : FreeT K.b (F.side m), Real.log (H.J (s • A e.1) / H.J 0), fun B e X t => ?_⟩
  unfold Flow.Ys Flow.Phi
  rw [Gs_tauq]
  have : ∀ f, expField (s • (B + ∑ i, t i • atLink (e i) (X i))) f = expSU (s • beta B e X f t) := by
    intro f
    have := slice_apply B e X t f
    simp only [expField, Pi.smul_apply, atLink]
    rw [this]
  simp_rw [this]
  ring

theorem rho_expSU_eq {ι : Type} (s : ℝ) (q : ι → SU N) (f : ι) (Y : Lie N) :
    rho (expSU (s • Y) * (q f)⁻¹) = 1 - tauq N s q f Y := by
  simp only [tauq, tau, rho_mul_inv, cinv, Tm]

theorem Ys_slice1 (H : HaarChart N) (s : ℝ) (A : Field (Torus (F.side m)) (Lie N)) :
    ∃ c : ℝ, ∀ (B : Field (Torus (F.side (m + 1))) (Lie N))
      (e : Link (Torus (F.side (m + 1)))) (X : Lie N) (t : ℝ),
      F.Ys m hm1 H s A (B + t • atLink e X) =
        c + s⁻¹ ^ 2 * ∑ f, (1 - tauq N s (F.Qf m hm1 (expField (s • A))) f
          (B f + t • (Pi.single e X : Link (Torus (F.side (m + 1))) → Lie N) f)) := by
  refine ⟨s⁻¹ ^ 2 * F.Wt m hm1.prev (expField (s • A)) -
    ∑ e : FreeT K.b (F.side m), Real.log (H.J (s • A e.1) / H.J 0), fun B e X t => ?_⟩
  unfold Flow.Ys Flow.Phi
  simp only [expField, Pi.smul_apply, Pi.add_apply, atLink, rho_expSU_eq]
  ring

theorem hasDerivAt_sum1 {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ι → Lie N → ℝ}
    (hτ : ∀ f, ContDiff ℝ 2 (τ f)) (b : ι → Lie N) (e : ι) (X : Lie N) :
    HasDerivAt (fun t : ℝ => ∑ f, (1 - τ f (b f + t • (Pi.single e X : ι → Lie N) f)))
      (-fderiv ℝ (τ e) (b e) X) 0 := by
  have hT : ∀ f, HasDerivAt (fun t : ℝ => 1 - τ f (b f + t • (Pi.single e X : ι → Lie N) f))
      (-fderiv ℝ (τ f) (b f) ((Pi.single e X : ι → Lie N) f)) 0 := by
    intro f
    have h1 : HasDerivAt (fun t : ℝ => b f + t • (Pi.single e X : ι → Lie N) f)
        ((Pi.single e X : ι → Lie N) f) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((Pi.single e X : ι → Lie N) f)).const_add (b f)
    have h2 : HasFDerivAt (τ f) (fderiv ℝ (τ f) (b f)) (b f + (0 : ℝ) • (Pi.single e X : ι → Lie N) f) := by
      simpa using (((hτ f).differentiable (by norm_num)) (b f)).hasFDerivAt
    have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (h2.comp_hasDerivAt (0 : ℝ) h1)
    refine this.congr_deriv ?_
    simp
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun f _ => hT f)
  refine this.congr_deriv ?_
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    simp [hf]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Phi1_eq {ι : Type} [Fintype ι] [DecidableEq ι] (α s : ℝ) (b : ι → Lie N) (e : Fin 2 → ι)
    (X : Fin 2 → Lie N) (a : Fin 2) (q : ι → SU N) :
    Phi1 α s b e X a q = -α * fderiv ℝ (tauq N s q (e a)) (b (e a)) (X a) := by
  unfold Phi1
  rw [dGL_single, Finset.sum_eq_single (e a)]
  · simp [beta, coef]
  · intro f _ hf
    rw [coef_eq_zero e X a hf, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem scoreL_eq (H : HaarChart N) {s : ℝ} (hs : TBounds N s)
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (e : Link (Torus (F.side (m + 1)))) (X : Lie N) (e' : Fin 2 → Link (Torus (F.side (m + 1))))
    (X' : Fin 2 → Lie N) (a : Fin 2) (hea : e' a = e) (hXa : X' a = X) :
    _root_.YMFlow.Hessian.scoreL F m hm1 H s e X A B =
      Phi1 (s⁻¹ ^ 2) s B e' X' a (F.Qf m hm1 (expField (s • A))) := by
  obtain ⟨c, hc⟩ := Ys_slice1 (hm1 := hm1) H s A
  rw [Phi1_eq, hea, hXa]
  unfold _root_.YMFlow.Hessian.scoreL
  have h1 : (![e] : Fin 1 → Link (Torus (F.side (m + 1)))) = fun _ => e := by
    funext i; fin_cases i; rfl
  have h2 : (![X] : Fin 1 → Lie N) = fun _ => X := by
    funext i; fin_cases i; rfl
  rw [h1, h2]
  refine dirDeriv_one _ _ _ _ ?_
  have hf : (fun t : ℝ => F.Ys m hm1 H s A (B + t • atLink e X)) = fun t : ℝ =>
      c + s⁻¹ ^ 2 * ∑ f, (1 - tauq N s (F.Qf m hm1 (expField (s • A))) f
          (B f + t • (Pi.single e X : Link (Torus (F.side (m + 1))) → Lie N) f)) :=
    funext fun t => hc B e X t
  rw [hf]
  have := (hasDerivAt_sum1 (fun f => tauq_contDiff hs (F.Qf m hm1 (expField (s • A))) f) B e X).const_mul
    (s⁻¹ ^ 2) |>.const_add c
  refine this.congr_deriv ?_
  ring

theorem fderiv2_apply {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (t u v : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ g) t u v = fderiv ℝ (fun y => fderiv ℝ g y v) t u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) t :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) t
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v t)
  rw [h1.fderiv]
  simp

theorem scoreL2_eq (H : HaarChart N) {s : ℝ} (hs : TBounds N s)
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X₁ X₂ : Lie N) :
    _root_.YMFlow.Hessian.scoreL2 F m hm1 H s e₁ e₂ X₁ X₂ A B =
      Phi2 (s⁻¹ ^ 2) s B ![e₁, e₂] ![X₁, X₂] 0 1 (F.Qf m hm1 (expField (s • A))) := by
  obtain ⟨c, hc⟩ := Ys_slice (hm1 := hm1) H s A
  unfold _root_.YMFlow.Hessian.scoreL2 dirDeriv
  set q := F.Qf m hm1 (expField (s • A)) with hq
  have hf : (fun t : Fin 2 → ℝ => F.Ys m hm1 H s A
      (B + ∑ i, t i • atLink (![e₁, e₂] i) (![X₁, X₂] i))) =
      fun t => c + s⁻¹ ^ 2 * Gs (tauq N s q) B ![e₁, e₂] ![X₁, X₂] t :=
    funext fun t => hc B _ _ t
  rw [hf, iteratedFDeriv_two_apply]
  have hτ := fun f => tauq_contDiff hs q f
  have hGs := contDiff_Gs hτ B ![e₁, e₂] ![X₁, X₂]
  have hg : ContDiff ℝ 2 (fun t : Fin 2 → ℝ => c + s⁻¹ ^ 2 * Gs (tauq N s q) B ![e₁, e₂] ![X₁, X₂] t) :=
    contDiff_const.add (contDiff_const.mul hGs)
  have hfd : ∀ y, fderiv ℝ (fun t : Fin 2 → ℝ => c + s⁻¹ ^ 2 *
      Gs (tauq N s q) B ![e₁, e₂] ![X₁, X₂] t) y = s⁻¹ ^ 2 • dGL (tauq N s q) B ![e₁, e₂] ![X₁, X₂] y := by
    intro y
    exact (((hasFDerivAt_Gs hτ B ![e₁, e₂] ![X₁, X₂] y).const_mul (s⁻¹ ^ 2)).const_add c).fderiv
  rw [fderiv2_apply hg]
  have e1 : (fun y => fderiv ℝ (fun t : Fin 2 → ℝ => c + s⁻¹ ^ 2 *
      Gs (tauq N s q) B ![e₁, e₂] ![X₁, X₂] t) y (Pi.single 1 1)) =
      fun y => s⁻¹ ^ 2 * dGL (tauq N s q) B ![e₁, e₂] ![X₁, X₂] y (Pi.single 1 1) := by
    funext y
    rw [hfd]
    simp
  rw [e1]
  have h2 := (hasFDerivAt_dGs hτ B ![e₁, e₂] ![X₁, X₂] 1 0).const_mul (s⁻¹ ^ 2)
  rw [h2.fderiv]
  simp [Phi2]

end YMFlow.M1.Hessian
