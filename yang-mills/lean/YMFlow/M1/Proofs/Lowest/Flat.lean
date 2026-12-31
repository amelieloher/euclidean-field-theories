module

public import YMFlow.M1.Proofs.Lowest.Sym
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# A Leibniz rule for functions flat at a point (helper)

If `W` is a smooth family of linear forms whose derivatives of order `< n` vanish at `x`, and `ξ` is
smooth, then the `n`-th derivative of `B ↦ W B (ξ B)` at `x` is `D^n W(x) · ξ(x)`: only the terms
in which all `n` derivatives fall on `W` survive. Applied to `W = Df` and a vector field `ξ` with
`Df(B)(ξ B) = 0`, this gives `D^{n+1} f(x)[…, ξ(x)] = 0` when `D^j f(x) = 0` for `1 ≤ j ≤ n`.
-/

public section

namespace YMFlow.M1.Lowest

open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated derivatives at a point depend only on the germ of the function. -/
theorem iteratedFDeriv_congr_eventually {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (h : f =ᶠ[nhds x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact Filter.EventuallyEq.iteratedFDerivWithin_eq (by simpa using h) h.self_of_nhds n

/-- If the derivative of order `i + 1` vanishes at `x`, so does the derivative of order `i` of `Df`. -/
theorem iteratedFDeriv_fderiv_eq_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {i : ℕ} (h : iteratedFDeriv ℝ (i + 1) f x = 0) :
    iteratedFDeriv ℝ i (fun y => fderiv ℝ f y) x = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right] at h
  exact (continuousMultilinearCurryRightEquiv' ℝ i E F).symm.map_eq_zero_iff.mp h

theorem flat_leibniz (n : ℕ) : ∀ (W : E → (E →L[ℝ] ℝ)) (ξ : E → E) (x : E),
    ContDiffAt ℝ (n : WithTop ℕ∞) W x → ContDiffAt ℝ (n : WithTop ℕ∞) ξ x →
    (∀ i < n, iteratedFDeriv ℝ i W x = 0) → ∀ m : Fin n → E,
      iteratedFDeriv ℝ n (fun B => W B (ξ B)) x m = iteratedFDeriv ℝ n W x m (ξ x) := by
  induction n with
  | zero =>
    intro W ξ x _ _ _ m
    simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro W ξ x hW hξ hflat m
    set a := m (Fin.last n) with ha
    have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) W y ∧
        ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) ξ y := by
      filter_upwards [hW.eventually (by simp), hξ.eventually (by simp)] with y h1 h2 using ⟨h1, h2⟩
    have hWn : ContDiffAt ℝ (n : WithTop ℕ∞) W x := hW.of_le (by exact_mod_cast Nat.le_succ n)
    have hξn : ContDiffAt ℝ (n : WithTop ℕ∞) ξ x := hξ.of_le (by exact_mod_cast Nat.le_succ n)
    have hFW : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ W) x := hW.fderiv_right (by norm_cast)
    have hFξ : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ ξ) x := hξ.fderiv_right (by norm_cast)
    have hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun B => W B (ξ B)) x := hW.clm_apply hξ
    have hFu : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ (fun B => W B (ξ B))) x :=
      hu.fderiv_right (by norm_cast)
    -- the derivative of `u`, applied to `a`
    have hA : iteratedFDeriv ℝ (n + 1) (fun B => W B (ξ B)) x m =
        iteratedFDeriv ℝ n (fun y => fderiv ℝ (fun B => W B (ξ B)) y a) x (Fin.init m) := by
      rw [iteratedFDeriv_succ_apply_right]
      have := (ContinuousLinearMap.apply ℝ ℝ a).iteratedFDeriv_comp_left hFu (i := n) le_rfl
      exact (congrArg (fun L => L (Fin.init m)) this).symm
    have hB : (fun y => fderiv ℝ (fun B => W B (ξ B)) y a) =ᶠ[nhds x]
        (fun y => fderiv ℝ W y a (ξ y)) + (fun y => W y (fderiv ℝ ξ y a)) := by
      filter_upwards [hev] with y ⟨h1, h2⟩
      rw [fderiv_clm_apply (h1.differentiableAt (by norm_cast))
        (h2.differentiableAt (by norm_cast))]
      simp [add_comm]
    have hW1 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => fderiv ℝ W y a) x :=
      hFW.clm_apply contDiffAt_const
    have hξ2 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => fderiv ℝ ξ y a) x :=
      hFξ.clm_apply contDiffAt_const
    have hu1 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => fderiv ℝ W y a (ξ y)) x :=
      hW1.clm_apply hξn
    have hu2 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => W y (fderiv ℝ ξ y a)) x :=
      hWn.clm_apply hξ2
    have hflat1 : ∀ i < n, iteratedFDeriv ℝ i (fun y => fderiv ℝ W y a) x = 0 := by
      intro i hi
      have h0 : iteratedFDeriv ℝ i (fun y => fderiv ℝ W y) x = 0 :=
        iteratedFDeriv_fderiv_eq_zero (hflat (i + 1) (by omega))
      have := (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).iteratedFDeriv_comp_left
        (hFW) (i := i) (by exact_mod_cast hi.le)
      have h3 : iteratedFDeriv ℝ i (fun y => fderiv ℝ W y a) x =
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).compContinuousMultilinearMap
            (iteratedFDeriv ℝ i (fun y => fderiv ℝ W y) x) := this
      rw [h3, h0]
      ext; simp
    have e1 := ih (fun y => fderiv ℝ W y a) ξ x hW1 hξn hflat1 (Fin.init m)
    have e2 := ih W (fun y => fderiv ℝ ξ y a) x hWn hξ2
      (fun i hi => hflat i (by omega)) (Fin.init m)
    rw [hA, iteratedFDeriv_congr_eventually hB, iteratedFDeriv_add_apply hu1 hu2]
    simp only [add_apply]
    rw [e1, e2, hflat n (by omega)]
    have := (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).iteratedFDeriv_comp_left
        (hFW) (i := n) le_rfl
    have h3 : iteratedFDeriv ℝ n (fun y => fderiv ℝ W y a) x =
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).compContinuousMultilinearMap
            (iteratedFDeriv ℝ n (fun y => fderiv ℝ W y) x) := this
    rw [h3, iteratedFDeriv_succ_apply_right]
    simp [ha]

/-- If `Df(B)(ξ B) = 0` near `0`, and the derivatives of order `1, …, n` of `f` vanish at `0`,
then `D^{n+1} f(0)` vanishes when one of its arguments is `ξ(0)` (in any position, by the symmetry of
the iterated derivative). -/
theorem iteratedFDeriv_eq_zero_of_flat {n : ℕ} {f : E → ℝ} {ξ : E → E}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f 0) (hξ : ContDiffAt ℝ (n : WithTop ℕ∞) ξ 0)
    (hid : ∀ᶠ B in nhds (0 : E), fderiv ℝ f B (ξ B) = 0)
    (hflat : ∀ j, 1 ≤ j → j ≤ n → iteratedFDeriv ℝ j f 0 = 0)
    (i : Fin (n + 1)) (v : Fin (n + 1) → E) (hv : v i = ξ 0) :
    iteratedFDeriv ℝ (n + 1) f 0 v = 0 := by
  have hW : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ f) 0 := hf.fderiv_right (by norm_cast)
  set σ := Equiv.swap i (Fin.last n) with hσ
  rw [← iteratedFDeriv_comp_perm (n + 1) f 0 hf σ v, iteratedFDeriv_succ_apply_right]
  have hl : (v ∘ σ) (Fin.last n) = ξ 0 := by simp [hσ, hv]
  rw [hl]
  have := flat_leibniz n (fun y => fderiv ℝ f y) ξ 0 hW hξ
    (fun k hk => iteratedFDeriv_fderiv_eq_zero (hflat (k + 1) (by omega) (by omega)))
    (Fin.init (v ∘ σ))
  rw [← this]
  have h0 : (fun B => fderiv ℝ f B (ξ B)) =ᶠ[nhds (0 : E)] fun _ => (0 : ℝ) := hid
  rw [iteratedFDeriv_congr_eventually h0]
  simp

end YMFlow.M1.Lowest
