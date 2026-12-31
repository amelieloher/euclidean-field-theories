module

public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.GaussPoly
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# SmoothEnergy: the gradient field, Taylor's inequality along it

For a function `Υ` of the fields with a `C¹` chart at `U`, `A ↦ Υ(exp(A)U)`: the derivative of
`t ↦ Υ(exp(t A) U)` at `0` is `Σ_e ⟨∇Υ(U)_e, A_e⟩` (`hasDerivAt_curve_lieGrad`), `‖∇Υ(U)_e‖` is bounded by the
bound on the first derivatives in unit directions (`norm_lieGrad_le`); and if the second derivative along
the curve is at least `-M ‖A‖²`, then `Υ(exp(ηA)U) - Υ(U) ≥ η⟨∇Υ,A⟩ - M η² ‖A‖²/2` (`taylor_lower`).
-/

@[expose] public section

open scoped ContDiff

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {R : Type} [Fintype (Link R)] [DecidableEq R]

/-- The chart function `A ↦ Υ(exp(A) U)` on all fields. -/
noncomputable abbrev chartF (Υ : Field R (SU N) → ℝ) (U : Field R (SU N)) : Field R (Lie N) → ℝ :=
  fun A => Υ (expMul A U)

omit [DecidableEq R] in
theorem hasDerivAt_curve {Υ : Field R (SU N) → ℝ} {U : Field R (SU N)}
    (hc : DifferentiableAt ℝ (chartF Υ U) 0) (A : Field R (Lie N)) :
    HasDerivAt (fun t : ℝ => Υ (expMul (t • A) U)) (fderiv ℝ (chartF Υ U) 0 A) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • A) A 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const A
  have h2 : HasFDerivAt (chartF Υ U) (fderiv ℝ (chartF Υ U) 0) ((0 : ℝ) • A) := by
    rw [zero_smul]; exact hc.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- `X ↦ Υ(exp(X at e) U)` is the chart composed with the inclusion of the link `e`. -/
theorem fderiv_link {Υ : Field R (SU N) → ℝ} {U : Field R (SU N)}
    (hc : DifferentiableAt ℝ (chartF Υ U) 0) (e : Link R) (X : Lie N) :
    fderiv ℝ (fun X : Lie N => Υ (expMul (atLink e X) U)) 0 X =
      fderiv ℝ (chartF Υ U) 0 (atLink e X) := by
  have hs : HasFDerivAt (fun X : Lie N => (atLink e X : Field R (Lie N)))
      (ContinuousLinearMap.single ℝ (fun _ : Link R => Lie N) e) 0 :=
    (ContinuousLinearMap.single ℝ (fun _ : Link R => Lie N) e).hasFDerivAt
  have h2 : HasFDerivAt (chartF Υ U) (fderiv ℝ (chartF Υ U) 0)
      ((fun X : Lie N => (atLink e X : Field R (Lie N))) 0) := by
    have : (fun X : Lie N => (atLink e X : Field R (Lie N))) 0 = 0 := by simp [atLink]
    rw [this]; exact hc.hasFDerivAt
  have := (h2.comp (0 : Lie N) hs).fderiv
  rw [show (fun X : Lie N => Υ (expMul (atLink e X) U)) = chartF Υ U ∘ (fun X : Lie N => atLink e X)
    from rfl, this]
  simp [atLink]

theorem fderiv_eq_sum_link {Υ : Field R (SU N) → ℝ} {U : Field R (SU N)} (A : Field R (Lie N)) :
    fderiv ℝ (chartF Υ U) 0 A = ∑ e, fderiv ℝ (chartF Υ U) 0 (atLink e (A e)) := by
  conv_lhs => rw [← Finset.univ_sum_single A]
  rw [map_sum]
  rfl

theorem hasDerivAt_curve_lieGrad {Υ : Field R (SU N) → ℝ} {U : Field R (SU N)}
    (hc : DifferentiableAt ℝ (chartF Υ U) 0) (A : Field R (Lie N)) :
    HasDerivAt (fun t : ℝ => Υ (expMul (t • A) U)) (∑ e, inner ℝ (lieGrad Υ U e) (A e)) 0 := by
  have := hasDerivAt_curve hc A
  rwa [fderiv_eq_sum_link, ← Finset.sum_congr rfl (fun e _ => (by
    rw [inner_lieGrad, fderiv_link hc] : inner ℝ (lieGrad Υ U e) (A e) =
      fderiv ℝ (chartF Υ U) 0 (atLink e (A e))))] at this

/-- The derivative along the gradient field is the sum of the squared norms. -/
theorem hasDerivAt_curve_grad {Υ : Field R (SU N) → ℝ} {U : Field R (SU N)}
    (hc : DifferentiableAt ℝ (chartF Υ U) 0) :
    HasDerivAt (fun t : ℝ => Υ (expMul (t • fun e => lieGrad Υ U e) U))
      (∑ e, ‖lieGrad Υ U e‖ ^ 2) 0 := by
  have := hasDerivAt_curve_lieGrad hc (fun e => lieGrad Υ U e)
  simpa [real_inner_self_eq_norm_sq] using this

/-- The gradient is bounded by the bound on the first derivatives in unit directions. -/
theorem norm_lieGrad_le {Υ : Field R (SU N) → ℝ} {U : Field R (SU N)} {M : ℝ}
    (hc : DifferentiableAt ℝ (chartF Υ U) 0)
    (hd1 : ∀ (e : Link R) (A : Field R (Lie N)), IsUnitFieldAt e A →
      |mixedDeriv Υ (fun _ : Fin 1 => A) U| ≤ M) (e : Link R) :
    ‖lieGrad Υ U e‖ ≤ M := by
  by_cases h0 : lieGrad Υ U e = 0
  · rw [h0, norm_zero]
    have := hd1 e (atLink e 0) ⟨fun f hf => by simp [atLink, hf], by simp [atLink]⟩ 
    exact (abs_nonneg _).trans this
  · set g := lieGrad Υ U e with hg
    have hn : 0 < ‖g‖ := norm_pos_iff.2 h0
    set X : Lie N := ‖g‖⁻¹ • g with hX
    have hXn : ‖X‖ ≤ 1 := by
      rw [hX, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hA : IsUnitFieldAt e (atLink e X : Field R (Lie N)) :=
      ⟨fun f hf => by simp [atLink, hf], by simpa [atLink] using hXn⟩
    have hmd := mixedDeriv_one Υ (atLink e X) U (hasDerivAt_curve hc (atLink e X))
    have hd := hd1 e _ hA
    rw [hmd, ← fderiv_link hc, ← inner_lieGrad] at hd
    have : inner ℝ g X = ‖g‖ := by
      rw [hX, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rwa [this, abs_of_pos hn] at hd

/-- The first derivative in a unit direction at `e` is at most the norm of the gradient at `e`. -/
theorem abs_mixedDeriv_le_norm_lieGrad {Υ : Field R (SU N) → ℝ} {U : Field R (SU N)}
    (hc : DifferentiableAt ℝ (chartF Υ U) 0) {e : Link R} {A : Field R (Lie N)}
    (hA : IsUnitFieldAt e A) : |mixedDeriv Υ (fun _ : Fin 1 => A) U| ≤ ‖lieGrad Υ U e‖ := by
  have hAe : A = atLink e (A e) := by
    funext f
    by_cases h : f = e
    · subst h; simp [atLink]
    · simp [atLink, h, hA.1 f h]
  have h1 : mixedDeriv Υ (fun _ : Fin 1 => A) U = inner ℝ (lieGrad Υ U e) (A e) := by
    rw [mixedDeriv_one Υ A U (hasDerivAt_curve hc A), inner_lieGrad, fderiv_link hc, ← hAe]
  rw [h1]
  calc |inner ℝ (lieGrad Υ U e) (A e)| ≤ ‖lieGrad Υ U e‖ * ‖A e‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖lieGrad Υ U e‖ * 1 := mul_le_mul_of_nonneg_left hA.2 (norm_nonneg _)
    _ = _ := mul_one _

/-- Taylor's inequality for a `C²` function with second derivative at least `-M` (one variable). -/
theorem taylor_lower {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {M : ℝ}
    (hM : ∀ s, -M ≤ iteratedDeriv 2 g s) {η : ℝ} (hη : 0 ≤ η) :
    g 0 + η * deriv g 0 - M * η ^ 2 / 2 ≤ g η := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg1 : Differentiable ℝ (deriv g) := by
    have := hg.differentiable_iteratedDeriv 1 (by norm_num)
    simpa [iteratedDeriv_one] using this
  have h2 : ∀ s, deriv (deriv g) s = iteratedDeriv 2 g s := fun s => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  -- the derivative of `deriv g + M t` is nonnegative
  have hk : Monotone fun t => deriv g t + M * t := by
    refine monotone_of_deriv_nonneg (hdg1.add (by fun_prop)) fun t => ?_
    have h5 : HasDerivAt (fun t => deriv g t + M * t) (deriv (deriv g) t + M * 1) t :=
      (hdg1 t).hasDerivAt.add ((hasDerivAt_id t).const_mul M)
    rw [h5.deriv, h2]
    have := hM t
    linarith
  have hhd : ∀ t, HasDerivAt (fun t => g t - g 0 - t * deriv g 0 + M * t ^ 2 / 2)
      (deriv g t - deriv g 0 + M * t) t := fun t => by
    have h1 := (hg1 t).hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => t * deriv g 0) (deriv g 0) t := by
      simpa using (hasDerivAt_id t).mul_const (deriv g 0)
    have h4 : HasDerivAt (fun t : ℝ => M * t ^ 2 / 2) (M * t) t := by
      have := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (M / 2)
      have e1 : (fun t : ℝ => M * t ^ 2 / 2) = fun x => M / 2 * (id x * id x) := by
        funext x; simp only [id]; ring
      rw [e1]
      exact this.congr_deriv (by simp only [id, mul_one]; ring)
    have := ((h1.sub_const (g 0)).sub h3).add h4
    exact this
  have hmono : MonotoneOn (fun t => g t - g 0 - t * deriv g 0 + M * t ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hhd t).continuousAt.continuousWithinAt)
      (fun t _ => (hhd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hhd t).deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
    have := hk ht0
    simp only [mul_zero, add_zero] at this
    linarith
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hη) hη
  simp only [mul_zero, sub_self, zero_mul, zero_pow two_ne_zero, zero_div, add_zero] at this
  linarith

end YMFlow.M1.SmoothEnergy
