module

public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Hessian, helper: the derivatives of a sum of scalar functions along a two-parameter slice

`G(t) = Σ_f (1 - τ_f(β_f(t)))`, `β_f(t) = b_f + Σ_i t_i [e_i = f] X_i`, for scalar `C²` functions `τ_f` of
the Lie algebra. Only the links `f ∈ {e_0, e_1}` contribute to the derivatives.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The direction `X_i` at the link `f` if `e_i = f`, else `0`. -/
def coef (e : Fin 2 → ι) (X : Fin 2 → Lie N) (f : ι) (i : Fin 2) : Lie N :=
  if e i = f then X i else 0

/-- The linear map `t ↦ Σ_i t_i coef_i(f)`. -/
def aL (e : Fin 2 → ι) (X : Fin 2 → Lie N) (f : ι) : (Fin 2 → ℝ) →L[ℝ] Lie N :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight (coef e X f i)

omit [Fintype ι] in
theorem aL_apply (e : Fin 2 → ι) (X : Fin 2 → Lie N) (f : ι) (t : Fin 2 → ℝ) :
    aL e X f t = ∑ i, t i • coef e X f i := by
  simp [aL]

omit [Fintype ι] in
theorem aL_single (e : Fin 2 → ι) (X : Fin 2 → Lie N) (f : ι) (j : Fin 2) :
    aL e X f (Pi.single j 1) = coef e X f j := by
  rw [aL_apply]
  simp [Pi.single_apply]

omit [Fintype ι] in
theorem coef_eq_zero (e : Fin 2 → ι) (X : Fin 2 → Lie N) {f : ι} (j : Fin 2) (h : f ≠ e j) :
    coef e X f j = 0 := by
  simp [coef, Ne.symm h]

/-- The Lie field `B + Σ_i t_i (X_i at e_i)` at the link `f`. -/
def beta (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N) (f : ι) (t : Fin 2 → ℝ) : Lie N :=
  b f + aL e X f t

omit [Fintype ι] in
theorem slice_apply (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N) (t : Fin 2 → ℝ) (f : ι) :
    (b + ∑ i, t i • (Pi.single (e i) (X i) : ι → Lie N)) f = beta b e X f t := by
  simp [beta, aL_apply, coef, Pi.single_apply, eq_comm]

/-- `Σ_f (1 - τ_f(β_f(t)))`. -/
def Gs (τ : ι → Lie N → ℝ) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N)
    (t : Fin 2 → ℝ) : ℝ :=
  ∑ f, (1 - τ f (beta b e X f t))

section Deriv

variable {τ : ι → Lie N → ℝ} (hτ : ∀ f, ContDiff ℝ 2 (τ f)) (b : ι → Lie N) (e : Fin 2 → ι)
  (X : Fin 2 → Lie N)

include hτ

theorem contDiff_Gs : ContDiff ℝ 2 (Gs τ b e X) := by
  refine ContDiff.sum fun f _ => contDiff_const.sub ?_
  exact (hτ f).comp (contDiff_const.add (aL e X f).contDiff)

/-- The first derivative of `Gs`, as a linear form. -/
def dGL (τ : ι → Lie N → ℝ) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N)
    (t : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  -∑ f, (fderiv ℝ (τ f) (beta b e X f t)).comp (aL e X f)

theorem hasFDerivAt_Gs (t : Fin 2 → ℝ) : HasFDerivAt (Gs τ b e X) (dGL τ b e X t) t := by
  have hT : ∀ f, HasFDerivAt (fun t => τ f (beta b e X f t))
      ((fderiv ℝ (τ f) (beta b e X f t)).comp (aL e X f)) t := by
    intro f
    have h1 : HasFDerivAt (fun t => beta b e X f t) (aL e X f) t :=
      (aL e X f).hasFDerivAt.const_add (b f)
    have h2 : HasFDerivAt (τ f) (fderiv ℝ (τ f) (beta b e X f t)) (beta b e X f t) :=
      (((hτ f).differentiable (by norm_num)) _).hasFDerivAt
    exact h2.comp t h1
  have := HasFDerivAt.fun_sum (u := Finset.univ) (fun f _ => (hasFDerivAt_const (1 : ℝ) t).sub (hT f))
  refine this.congr_fderiv ?_
  simp [dGL, Finset.sum_neg_distrib]

omit hτ in
theorem dGL_single (t : Fin 2 → ℝ) (j : Fin 2) :
    dGL τ b e X t (Pi.single j 1) = -∑ f, fderiv ℝ (τ f) (beta b e X f t) (coef e X f j) := by
  simp [dGL, aL_single]

/-- The derivative of `t ↦ dGL t (e_j)`, as a linear form. -/
def d2GL (τ : ι → Lie N → ℝ) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N) (j : Fin 2)
    (t : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  -∑ f, (ContinuousLinearMap.apply ℝ ℝ (coef e X f j)).comp
    ((fderiv ℝ (fderiv ℝ (τ f)) (beta b e X f t)).comp (aL e X f))

omit hτ in
theorem d2GL_single (j a : Fin 2) (t : Fin 2 → ℝ) :
    d2GL τ b e X j t (Pi.single a 1) =
      -∑ f, fderiv ℝ (fderiv ℝ (τ f)) (beta b e X f t) (coef e X f a) (coef e X f j) := by
  simp [d2GL, aL_single]

theorem hasFDerivAt_dGs (j : Fin 2) (t : Fin 2 → ℝ) :
    HasFDerivAt (fun t => dGL τ b e X t (Pi.single j 1)) (d2GL τ b e X j t) t := by
  have hd1 := fun f => (hτ f).fderiv_right (m := 1) (by norm_num)
  have e1 : (fun t => dGL τ b e X t (Pi.single j 1)) =
      fun t => -∑ f, fderiv ℝ (τ f) (beta b e X f t) (coef e X f j) :=
    funext fun t => dGL_single b e X t j
  rw [e1]
  have hT : ∀ f, HasFDerivAt (fun t => fderiv ℝ (τ f) (beta b e X f t) (coef e X f j))
      ((ContinuousLinearMap.apply ℝ ℝ (coef e X f j)).comp
        ((fderiv ℝ (fderiv ℝ (τ f)) (beta b e X f t)).comp (aL e X f))) t := by
    intro f
    have h1 : HasFDerivAt (fun t => beta b e X f t) (aL e X f) t :=
      (aL e X f).hasFDerivAt.const_add (b f)
    have h2 : HasFDerivAt (fderiv ℝ (τ f)) (fderiv ℝ (fderiv ℝ (τ f)) (beta b e X f t))
        (beta b e X f t) := (((hd1 f).differentiable (by norm_num)) _).hasFDerivAt
    have h2' : HasFDerivAt (fun t => fderiv ℝ (τ f) (beta b e X f t))
        ((fderiv ℝ (fderiv ℝ (τ f)) (beta b e X f t)).comp (aL e X f)) t :=
      HasFDerivAt.comp (g := fderiv ℝ (τ f)) (f := fun t => beta b e X f t) t h2 h1
    have h3 := h2'.clm_apply (hasFDerivAt_const (coef e X f j) t)
    refine h3.congr_fderiv ?_
    ext v
    simp
  have := (HasFDerivAt.fun_sum (u := Finset.univ) (fun f _ => hT f)).neg
  refine this.congr_fderiv ?_
  simp [d2GL]

end Deriv

section Bounds

variable {τ : ι → Lie N → ℝ} (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N)

theorem abs_dGL_single_le {m₁ : ℝ} (h1 : ∀ f Y Z, ‖Z‖ ≤ 1 → |fderiv ℝ (τ f) Y Z| ≤ m₁)
    (hX : ∀ i, ‖X i‖ ≤ 1) (t : Fin 2 → ℝ) (j : Fin 2) :
    |dGL τ b e X t (Pi.single j 1)| ≤ m₁ := by
  rw [dGL_single, abs_neg]
  rw [Finset.sum_eq_single (e j)]
  · refine h1 _ _ _ ?_
    simpa [coef] using hX j
  · intro f _ hf
    rw [coef_eq_zero e X j hf, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem abs_d2GL_single_le {m₂ : ℝ}
    (h2 : ∀ f Y Z Z', ‖Z‖ ≤ 1 → ‖Z'‖ ≤ 1 → |fderiv ℝ (fderiv ℝ (τ f)) Y Z Z'| ≤ m₂)
    (hX : ∀ i, ‖X i‖ ≤ 1) (t : Fin 2 → ℝ) (j a : Fin 2) :
    |d2GL τ b e X j t (Pi.single a 1)| ≤ m₂ := by
  rw [d2GL_single, abs_neg]
  rw [Finset.sum_eq_single (e a)]
  · refine h2 _ _ _ _ ?_ ?_ <;> simp only [coef] <;> split_ifs <;> simp [hX]
  · intro f _ hf
    rw [coef_eq_zero e X a hf, map_zero, zero_apply]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dGL_single_congr {τ' : ι → Lie N → ℝ} (h : ∀ i, τ (e i) = τ' (e i)) (t : Fin 2 → ℝ)
    (j : Fin 2) : dGL τ b e X t (Pi.single j 1) = dGL τ' b e X t (Pi.single j 1) := by
  rw [dGL_single, dGL_single]
  congr 1
  rw [Finset.sum_eq_single (e j), Finset.sum_eq_single (e j)]
  · rw [h j]
  · intro f _ hf; rw [coef_eq_zero e X j hf, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro f _ hf; rw [coef_eq_zero e X j hf, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem d2GL_single_congr {τ' : ι → Lie N → ℝ} (h : ∀ i, τ (e i) = τ' (e i)) (t : Fin 2 → ℝ)
    (j a : Fin 2) : d2GL τ b e X j t (Pi.single a 1) = d2GL τ' b e X j t (Pi.single a 1) := by
  rw [d2GL_single, d2GL_single]
  congr 1
  rw [Finset.sum_eq_single (e a), Finset.sum_eq_single (e a)]
  · rw [h a]
  · intro f _ hf; rw [coef_eq_zero e X a hf, map_zero, zero_apply]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro f _ hf; rw [coef_eq_zero e X a hf, map_zero, zero_apply]
  · intro h; exact absurd (Finset.mem_univ _) h

end Bounds

/-- A linear form on `ℝ²` bounded by `m` on the two basis vectors has norm at most `2m`. -/
theorem norm_le_of_single {L : (Fin 2 → ℝ) →L[ℝ] ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ j, |L (Pi.single j 1)| ≤ m) : ‖L‖ ≤ 2 * m := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin 2 → ℝ) := by
    ext i; simp [Pi.single_apply]
  rw [Real.norm_eq_abs]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  calc |∑ j, v j * L (Pi.single j 1)| ≤ ∑ j, |v j * L (Pi.single j 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 2, ‖v‖ * m := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (by simpa using norm_le_pi_norm v j) (h j) (abs_nonneg _) (norm_nonneg _)
    _ = 2 * m * ‖v‖ := by simp; ring

end YMFlow.M1.Hessian
