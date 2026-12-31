module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hessian, helper: the second derivative of `-log` of a parametric integral

`Λ(t) = ∫ w(x) exp(-α R(t,x)) dμ(x)` for `t ∈ ℝ²` is `C²` when `R ≥ 0` is `C²` in `t` with bounded
first and second derivatives (differentiation under the integral sign, twice), and then
`D²(c - log Λ)(0)(m₀,m₁) = E[φ₁₂] - E[φ₁φ₂] + E[φ₁]E[φ₂]` (Step 1 of the note's proof).
The second derivatives are handled through the scalar functions `t ↦ ∂_j R(t,x)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Hessian

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- The integrand `w(x) exp(-α R(t,x))`. -/
def psi (w : X → ℝ) (α : ℝ) (R : (Fin 2 → ℝ) → X → ℝ) (t : Fin 2 → ℝ) (x : X) : ℝ :=
  w x * Real.exp (-(α * R t x))

/-- `D_t R(t,x)`. -/
def DR (R : (Fin 2 → ℝ) → X → ℝ) (t : Fin 2 → ℝ) (x : X) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fun t => R t x) t

/-- `D_t (∂_j R)(t,x)`, `∂_j R = D_t R (e_j)`. -/
def D2c (R : (Fin 2 → ℝ) → X → ℝ) (j : Fin 2) (t : Fin 2 → ℝ) (x : X) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fun t => DR R t x (Pi.single j 1)) t

/-- The hypotheses of the differentiation under the integral sign. -/
structure Eng (μ : Measure X) (w : X → ℝ) (α : ℝ) (R : (Fin 2 → ℝ) → X → ℝ) (M : ℝ) : Prop where
  w_nonneg : ∀ x, 0 ≤ w x
  w_meas : Measurable w
  w_int : Integrable w μ
  α_nonneg : 0 ≤ α
  M_nonneg : 0 ≤ M
  R_nonneg : ∀ t x, 0 ≤ R t x
  R_smooth : ∀ x, ContDiff ℝ 2 (fun t => R t x)
  R_meas : ∀ t, Measurable (R t)
  DR_meas : ∀ t, AEStronglyMeasurable (DR R t) μ
  D2c_meas : ∀ j t, AEStronglyMeasurable (D2c R j t) μ
  DR_bound : ∀ t x, ‖DR R t x‖ ≤ M
  D2c_bound : ∀ j t x, ‖D2c R j t x‖ ≤ M

namespace Eng

variable {μ : Measure X} {w : X → ℝ} {α : ℝ} {R : (Fin 2 → ℝ) → X → ℝ} {M : ℝ}

/-- The first derivative of the integrand. -/
def Psi1 (w : X → ℝ) (α : ℝ) (R : (Fin 2 → ℝ) → X → ℝ) (t : Fin 2 → ℝ) (x : X) :
    (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (-(α * psi w α R t x)) • DR R t x

/-- The coordinate `j` of the first derivative of the integrand. -/
def P1 (w : X → ℝ) (α : ℝ) (R : (Fin 2 → ℝ) → X → ℝ) (j : Fin 2) (t : Fin 2 → ℝ) (x : X) : ℝ :=
  Psi1 w α R t x (Pi.single j 1)

/-- The derivative of the coordinate `j` of the first derivative of the integrand. -/
def P2 (w : X → ℝ) (α : ℝ) (R : (Fin 2 → ℝ) → X → ℝ) (j : Fin 2) (t : Fin 2 → ℝ) (x : X) :
    (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (-(α * psi w α R t x)) • D2c R j t x +
    (α ^ 2 * psi w α R t x * DR R t x (Pi.single j 1)) • DR R t x

theorem psi_nonneg (h : Eng μ w α R M) (t x) : 0 ≤ psi w α R t x :=
  mul_nonneg (h.w_nonneg x) (Real.exp_pos _).le

theorem psi_le (h : Eng μ w α R M) (t x) : psi w α R t x ≤ w x := by
  unfold psi
  have : Real.exp (-(α * R t x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg h.α_nonneg (h.R_nonneg t x)
    linarith
  calc w x * Real.exp (-(α * R t x)) ≤ w x * 1 :=
        mul_le_mul_of_nonneg_left this (h.w_nonneg x)
    _ = w x := mul_one _

theorem psi_meas (h : Eng μ w α R M) (t) : Measurable (psi w α R t) := by
  unfold psi
  exact h.w_meas.mul ((h.R_meas t).const_mul α |>.neg.exp)

theorem hasFDerivAt_psi (h : Eng μ w α R M) (x : X) (t) :
    HasFDerivAt (fun t => psi w α R t x) (Psi1 w α R t x) t := by
  have h1 : HasFDerivAt (fun t => R t x) (DR R t x) t :=
    ((h.R_smooth x).differentiable (by norm_num) t).hasFDerivAt
  have h2 := ((h1.const_mul α).neg.exp).const_mul (w x)
  refine h2.congr_fderiv ?_
  ext v
  simp [Psi1, psi]
  ring

theorem hasFDerivAt_P1 (h : Eng μ w α R M) (j : Fin 2) (x : X) (t) :
    HasFDerivAt (fun t => P1 w α R j t x) (P2 w α R j t x) t := by
  have hd : ContDiff ℝ 1 (fun t => fderiv ℝ (fun t => R t x) t) :=
    (h.R_smooth x).fderiv_right (m := 1) (by norm_num)
  have h3 : HasFDerivAt (fun t => DR R t x (Pi.single j 1)) (D2c R j t x) t := by
    have : DifferentiableAt ℝ (fun t => DR R t x (Pi.single j 1)) t := by
      have := (hd.differentiable (by norm_num) t)
      exact this.clm_apply (differentiableAt_const _)
    exact this.hasFDerivAt
  have hc : HasFDerivAt (fun t => -(α * psi w α R t x)) (-(α • Psi1 w α R t x)) t :=
    ((hasFDerivAt_psi h x t).const_mul α).neg
  have h4 := hc.mul h3
  have e : (fun t => P1 w α R j t x) = fun t => -(α * psi w α R t x) * DR R t x (Pi.single j 1) := by
    funext t; simp [P1, Psi1]
  rw [e]
  refine h4.congr_fderiv ?_
  ext v
  simp [P2, Psi1]
  ring

theorem norm_single_le (j : Fin 2) : ‖(Pi.single j (1 : ℝ) : Fin 2 → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem DR_single_le (h : Eng μ w α R M) (j t x) : |DR R t x (Pi.single j 1)| ≤ M := by
  have := (DR R t x).le_opNorm (Pi.single j (1 : ℝ) : Fin 2 → ℝ)
  rw [← Real.norm_eq_abs]
  calc _ ≤ ‖DR R t x‖ * ‖(Pi.single j (1 : ℝ) : Fin 2 → ℝ)‖ := this
    _ ≤ M * 1 := mul_le_mul (h.DR_bound t x) (norm_single_le j) (norm_nonneg _)
        ((norm_nonneg _).trans (h.DR_bound t x))
    _ = M := mul_one _

theorem P1_bound (h : Eng μ w α R M) (j t x) : ‖P1 w α R j t x‖ ≤ α * M * w x := by
  have h2 := psi_le h t x
  have h3 := psi_nonneg h t x
  have h1 := DR_single_le h j t x
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  have hw := h.w_nonneg x
  have hα := h.α_nonneg
  have e : P1 w α R j t x = -(α * psi w α R t x) * DR R t x (Pi.single j 1) := by
    simp [P1, Psi1]
  rw [e, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hα h3)]
  calc α * psi w α R t x * |DR R t x (Pi.single j 1)| ≤ α * w x * M := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hα) h1 (abs_nonneg _)
        exact mul_nonneg hα hw
    _ = α * M * w x := by ring

theorem P2_bound (h : Eng μ w α R M) (j t x) :
    ‖P2 w α R j t x‖ ≤ (α * M + α ^ 2 * M ^ 2) * w x := by
  unfold P2
  refine (norm_add_le _ _).trans ?_
  have h1 := h.DR_bound t x
  have h1' := h.D2c_bound j t x
  have h1'' := DR_single_le h j t x
  have h2 := psi_le h t x
  have h3 := psi_nonneg h t x
  have hM : 0 ≤ M := (norm_nonneg _).trans h1
  have hw := h.w_nonneg x
  have hα := h.α_nonneg
  have e1 : ‖(-(α * psi w α R t x)) • D2c R j t x‖ ≤ α * M * w x := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hα h3)]
    calc α * psi w α R t x * ‖D2c R j t x‖ ≤ α * w x * M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hα) h1' (norm_nonneg _) (mul_nonneg hα hw)
      _ = α * M * w x := by ring
  have e2 : ‖(α ^ 2 * psi w α R t x * DR R t x (Pi.single j 1)) • DR R t x‖ ≤
      α ^ 2 * M ^ 2 * w x := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg α) h3)]
    have : α ^ 2 * psi w α R t x * |DR R t x (Pi.single j 1)| * ‖DR R t x‖ ≤
        α ^ 2 * w x * M * M := by
      apply mul_le_mul _ h1 (norm_nonneg _) (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (sq_nonneg α)) h1'' (abs_nonneg _)
      exact mul_nonneg (sq_nonneg α) hw
    calc _ ≤ α ^ 2 * w x * M * M := this
      _ = α ^ 2 * M ^ 2 * w x := by ring
  calc _ ≤ α * M * w x + α ^ 2 * M ^ 2 * w x := add_le_add e1 e2
    _ = _ := by ring

theorem Psi1_meas (h : Eng μ w α R M) (t) : AEStronglyMeasurable (Psi1 w α R t) μ := by
  unfold Psi1
  have : AEStronglyMeasurable (fun x => -(α * psi w α R t x)) μ :=
    (((psi_meas h t).const_mul α).neg).aestronglyMeasurable
  exact this.smul (h.DR_meas t)

theorem P1_meas (h : Eng μ w α R M) (j t) : AEStronglyMeasurable (P1 w α R j t) μ :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin 2 → ℝ)).continuous.comp_aestronglyMeasurable
    (Psi1_meas h t)

theorem P2_meas (h : Eng μ w α R M) (j t) : AEStronglyMeasurable (P2 w α R j t) μ := by
  unfold P2
  have h1 : AEStronglyMeasurable (fun x => -(α * psi w α R t x)) μ :=
    (((psi_meas h t).const_mul α).neg).aestronglyMeasurable
  refine (h1.smul (h.D2c_meas j t)).add ?_
  have h2 : AEStronglyMeasurable (fun x => α ^ 2 * psi w α R t x * DR R t x (Pi.single j 1)) μ :=
    (((psi_meas h t).const_mul (α ^ 2)).aestronglyMeasurable).mul
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin 2 → ℝ)).continuous.comp_aestronglyMeasurable
        (h.DR_meas t))
  exact h2.smul (h.DR_meas t)

theorem psi_int (h : Eng μ w α R M) (t) : Integrable (psi w α R t) μ :=
  h.w_int.mono' (psi_meas h t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (psi_nonneg h t x)]; exact psi_le h t x)

theorem Psi1_bound (h : Eng μ w α R M) (t x) : ‖Psi1 w α R t x‖ ≤ α * M * w x := by
  unfold Psi1
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg h.α_nonneg (psi_nonneg h t x))]
  have h1 := h.DR_bound t x
  have h2 := psi_le h t x
  have hM : 0 ≤ M := (norm_nonneg _).trans h1
  calc α * psi w α R t x * ‖DR R t x‖ ≤ α * w x * M := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2 h.α_nonneg) h1 (norm_nonneg _)
        exact mul_nonneg h.α_nonneg (h.w_nonneg x)
    _ = α * M * w x := by ring

theorem Psi1_int (h : Eng μ w α R M) (t) : Integrable (Psi1 w α R t) μ :=
  (h.w_int.const_mul (α * M)).mono' (Psi1_meas h t)
    (Filter.Eventually.of_forall fun x => Psi1_bound h t x)

theorem P1_int (h : Eng μ w α R M) (j t) : Integrable (P1 w α R j t) μ :=
  (h.w_int.const_mul (α * M)).mono' (P1_meas h j t)
    (Filter.Eventually.of_forall fun x => P1_bound h j t x)

theorem P2_int (h : Eng μ w α R M) (j t) : Integrable (P2 w α R j t) μ :=
  (h.w_int.const_mul (α * M + α ^ 2 * M ^ 2)).mono' (P2_meas h j t)
    (Filter.Eventually.of_forall fun x => P2_bound h j t x)

/-- `Λ(t) = ∫ w e^{-αR(t)}`. -/
def Lam (μ : Measure X) (w : X → ℝ) (α : ℝ) (R : (Fin 2 → ℝ) → X → ℝ) (t : Fin 2 → ℝ) : ℝ :=
  ∫ x, psi w α R t x ∂μ

theorem hasFDerivAt_Lam (h : Eng μ w α R M) (t) :
    HasFDerivAt (Lam μ w α R) (∫ x, Psi1 w α R t x ∂μ) t := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := Psi1 w α R) (bound := fun x => α * M * w x)
    (s := Set.univ) Filter.univ_mem (Filter.Eventually.of_forall fun t => (psi_meas h t).aestronglyMeasurable)
    (psi_int h t) (Psi1_meas h t) (Filter.Eventually.of_forall fun x t _ => Psi1_bound h t x)
    (h.w_int.const_mul (α * M)) (Filter.Eventually.of_forall fun x t _ => hasFDerivAt_psi h x t)

theorem fderiv_Lam_apply (h : Eng μ w α R M) (t v) :
    fderiv ℝ (Lam μ w α R) t v = ∫ x, Psi1 w α R t x v ∂μ := by
  rw [(hasFDerivAt_Lam h t).fderiv, ContinuousLinearMap.integral_apply (Psi1_int h t)]

theorem hasFDerivAt_G (h : Eng μ w α R M) (j : Fin 2) (t) :
    HasFDerivAt (fun t => ∫ x, P1 w α R j t x ∂μ) (∫ x, P2 w α R j t x ∂μ) t := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := P2 w α R j)
    (bound := fun x => (α * M + α ^ 2 * M ^ 2) * w x)
    (s := Set.univ) Filter.univ_mem (Filter.Eventually.of_forall fun t => P1_meas h j t)
    (P1_int h j t) (P2_meas h j t) (Filter.Eventually.of_forall fun x t _ => P2_bound h j t x)
    (h.w_int.const_mul _) (Filter.Eventually.of_forall fun x t _ => hasFDerivAt_P1 h j x t)

theorem continuous_G2 (h : Eng μ w α R M) (j : Fin 2) :
    Continuous (fun t => ∫ x, P2 w α R j t x ∂μ) := by
  refine continuous_of_dominated (bound := fun x => (α * M + α ^ 2 * M ^ 2) * w x)
    (fun t => P2_meas h j t) (fun t => Filter.Eventually.of_forall fun x => P2_bound h j t x)
    (h.w_int.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  have hd : ContDiff ℝ 1 (fun t => fderiv ℝ (fun t => R t x) t) :=
    (h.R_smooth x).fderiv_right (m := 1) (by norm_num)
  have hc : Continuous (fun t => DR R t x) := hd.continuous
  have hcj : Continuous (fun t => DR R t x (Pi.single j 1)) :=
    hc.clm_apply continuous_const
  have hdd : Continuous (fun t => D2c R j t x) := by
    have : ContDiff ℝ 1 (fun t => DR R t x (Pi.single j 1)) :=
      hd.clm_apply contDiff_const
    exact this.continuous_fderiv (by norm_num)
  have hR : Continuous (fun t => R t x) := (h.R_smooth x).continuous
  have hp : Continuous (fun t => psi w α R t x) := by
    unfold psi; fun_prop
  unfold P2
  refine Continuous.add ?_ ?_
  · exact (continuous_const.mul hp).neg.smul hdd
  · exact ((continuous_const.mul hp).mul hcj).smul hc

theorem contDiff_Lam (h : Eng μ w α R M) : ContDiff ℝ 2 (Lam μ w α R) := by
  have h1 : Differentiable ℝ (Lam μ w α R) := fun t => (hasFDerivAt_Lam h t).differentiableAt
  have hG : ∀ j, ContDiff ℝ 1 (fun t => ∫ x, P1 w α R j t x ∂μ) := by
    intro j
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun t => (hasFDerivAt_G h j t).differentiableAt, ?_⟩
    have : fderiv ℝ (fun t => ∫ x, P1 w α R j t x ∂μ) = fun t => ∫ x, P2 w α R j t x ∂μ :=
      funext fun t => (hasFDerivAt_G h j t).fderiv
    rw [this]
    exact continuous_G2 h j
  have : ContDiff ℝ 1 (fderiv ℝ (Lam μ w α R)) := by
    rw [contDiff_clm_apply_iff]
    intro v
    have e : ∀ t, fderiv ℝ (Lam μ w α R) t v =
        ∑ j, v j * ∫ x, P1 w α R j t x ∂μ := by
      intro t
      have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin 2 → ℝ) := by
        ext i; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, fderiv_Lam_apply h, smul_eq_mul]
      rfl
    simp_rw [e]
    exact ContDiff.sum fun j _ => contDiff_const.mul (hG j)
  have e : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [e, contDiff_succ_iff_fderiv]
  exact ⟨h1, by simp, this⟩

end Eng

/-- The second derivative of `c - log Λ`. -/
theorem neglog_hess {Λ : (Fin 2 → ℝ) → ℝ} (hΛ : ContDiff ℝ 2 Λ) (hpos : ∀ t, 0 < Λ t) (c : ℝ)
    (t u v : Fin 2 → ℝ) :
    ContDiff ℝ 2 (fun t => c - Real.log (Λ t)) ∧
    fderiv ℝ (fderiv ℝ (fun t => c - Real.log (Λ t))) t u v =
      -(fderiv ℝ (fun y => fderiv ℝ Λ y v) t u) / Λ t +
        fderiv ℝ Λ t u * fderiv ℝ Λ t v / Λ t ^ 2 := by
  have hne : ∀ y, Λ y ≠ 0 := fun y => (hpos y).ne'
  have hdiff : Differentiable ℝ Λ := hΛ.differentiable (by norm_num)
  refine ⟨contDiff_const.sub (hΛ.log hne), ?_⟩
  have hfd : fderiv ℝ (fun t => c - Real.log (Λ t)) = fun y => -((Λ y)⁻¹ • fderiv ℝ Λ y) := by
    funext y
    have := ((hdiff y).hasFDerivAt.log (hne y)).const_sub c
    rw [this.fderiv]
  have hd1 : ContDiff ℝ 1 (fderiv ℝ Λ) := hΛ.fderiv_right (m := 1) (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ Λ) := hd1.differentiable (by norm_num)
  have hg1 : HasFDerivAt (fun y => -(Λ y)⁻¹) ((Λ t ^ 2)⁻¹ • fderiv ℝ Λ t) t := by
    have := ((hasDerivAt_inv (hne t)).comp_hasFDerivAt t (hdiff t).hasFDerivAt).neg
    refine this.congr_fderiv ?_
    simp
  have hg2 : HasFDerivAt (fun y => fderiv ℝ Λ y v) (fderiv ℝ (fun y => fderiv ℝ Λ y v) t) t :=
    ((hdd.clm_apply (differentiable_const v)) t).hasFDerivAt
  have hdh : DifferentiableAt ℝ (fderiv ℝ (fun t => c - Real.log (Λ t))) t := by
    rw [hfd]
    have h1 : DifferentiableAt ℝ (fun y => (Λ y)⁻¹) t := (hdiff t).inv (hne t)
    exact (h1.smul (hdd t)).neg
  have h1 := hdh.hasFDerivAt.clm_apply (hasFDerivAt_const v t)
  have e : (fun y => (fderiv ℝ (fun t => c - Real.log (Λ t)) y) v) =
      fun y => -(Λ y)⁻¹ * fderiv ℝ Λ y v := by
    funext y; rw [hfd]; simp
  rw [e] at h1
  have h2 := hg1.mul hg2
  have h3 := congrArg (fun L => L u) (h1.unique h2)
  simp at h3
  rw [h3]
  have : Λ t ≠ 0 := hne t
  field_simp

namespace Eng

variable {μ : Measure X} {w : X → ℝ} {α : ℝ} {R : (Fin 2 → ℝ) → X → ℝ} {M : ℝ}

/-- The normalised average `E[f] = ∫ w e^{-αR(0)} f / ∫ w e^{-αR(0)}`. -/
def avg (μ : Measure X) (w : X → ℝ) (α : ℝ) (R : (Fin 2 → ℝ) → X → ℝ) (f : X → ℝ) : ℝ :=
  (∫ x, psi w α R 0 x * f x ∂μ) / Lam μ w α R 0

/-- `φ_a = α ∂_a R(0,·)`. -/
def phi1 (α : ℝ) (R : (Fin 2 → ℝ) → X → ℝ) (a : Fin 2) (x : X) : ℝ :=
  α * DR R 0 x (Pi.single a 1)

/-- `φ_{ab} = α ∂_a ∂_b R(0,·)`. -/
def phi2 (α : ℝ) (R : (Fin 2 → ℝ) → X → ℝ) (a b : Fin 2) (x : X) : ℝ :=
  α * D2c R b 0 x (Pi.single a 1)

theorem hess_formula (h : Eng μ w α R M) (hpos : ∀ t, 0 < Lam μ w α R t) (c : ℝ) (a b : Fin 2) :
    ContDiff ℝ 2 (fun t => c - Real.log (Lam μ w α R t)) ∧
    fderiv ℝ (fderiv ℝ (fun t => c - Real.log (Lam μ w α R t))) 0 (Pi.single a 1) (Pi.single b 1) =
      avg μ w α R (phi2 α R a b) - avg μ w α R (fun x => phi1 α R a x * phi1 α R b x) +
        avg μ w α R (phi1 α R a) * avg μ w α R (phi1 α R b) := by
  obtain ⟨hc, hf⟩ := neglog_hess (contDiff_Lam h) hpos c 0 (Pi.single a 1) (Pi.single b 1)
  refine ⟨hc, ?_⟩
  rw [hf]
  have hZ : Lam μ w α R 0 ≠ 0 := (hpos 0).ne'
  have hint : ∀ f : X → ℝ, (∃ C, ∀ x, |f x| ≤ C) → AEStronglyMeasurable f μ →
      Integrable (fun x => psi w α R 0 x * f x) μ := by
    intro f ⟨C, hC⟩ hm
    refine (h.w_int.mul_const C).mono' ((psi_meas h 0).aestronglyMeasurable.mul hm) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (psi_nonneg h 0 x), Real.norm_eq_abs]
    exact mul_le_mul (psi_le h 0 x) (hC x) (abs_nonneg _) (h.w_nonneg x)
  have d1 : ∀ a, fderiv ℝ (Lam μ w α R) 0 (Pi.single a 1) = -∫ x, psi w α R 0 x * phi1 α R a x ∂μ := by
    intro a
    rw [fderiv_Lam_apply h, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [Psi1, phi1]
    ring
  have d2 : fderiv ℝ (fun y => fderiv ℝ (Lam μ w α R) y (Pi.single b 1)) 0 (Pi.single a 1) =
      ∫ x, psi w α R 0 x * (phi1 α R a x * phi1 α R b x - phi2 α R a b x) ∂μ := by
    have : (fun y => fderiv ℝ (Lam μ w α R) y (Pi.single b 1)) =
        fun y => ∫ x, P1 w α R b y x ∂μ := by
      funext y; rw [fderiv_Lam_apply h]; rfl
    rw [this, (hasFDerivAt_G h b 0).fderiv, ContinuousLinearMap.integral_apply (P2_int h b 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [P2, phi1, phi2]
    ring
  rw [d1 a, d1 b, d2]
  have hM : 0 ≤ M := h.M_nonneg
  have m1 : ∀ a, AEStronglyMeasurable (phi1 α R a) μ := fun a =>
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : Fin 2 → ℝ)).continuous.comp_aestronglyMeasurable
      (h.DR_meas 0)).const_mul α
  have m2 : ∀ a b, AEStronglyMeasurable (phi2 α R a b) μ := fun a b =>
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : Fin 2 → ℝ)).continuous.comp_aestronglyMeasurable
      (h.D2c_meas b 0)).const_mul α
  have b1 : ∀ a x, |phi1 α R a x| ≤ α * M := fun a x => by
    unfold phi1
    rw [abs_mul, abs_of_nonneg h.α_nonneg]
    exact mul_le_mul_of_nonneg_left (DR_single_le h a 0 x) h.α_nonneg
  have b2 : ∀ a b x, |phi2 α R a b x| ≤ α * M := fun a b x => by
    unfold phi2
    rw [abs_mul, abs_of_nonneg h.α_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ h.α_nonneg
    have := (D2c R b 0 x).le_opNorm (Pi.single a (1 : ℝ) : Fin 2 → ℝ)
    rw [← Real.norm_eq_abs]
    calc _ ≤ ‖D2c R b 0 x‖ * ‖(Pi.single a (1 : ℝ) : Fin 2 → ℝ)‖ := this
      _ ≤ M * 1 := mul_le_mul (h.D2c_bound b 0 x) (norm_single_le a) (norm_nonneg _) hM
      _ = M := mul_one _
  have i1 := fun a => hint (phi1 α R a) ⟨α * M, b1 a⟩ (m1 a)
  have i2 := hint (phi2 α R a b) ⟨α * M, b2 a b⟩ (m2 a b)
  have i3 := hint (fun x => phi1 α R a x * phi1 α R b x) ⟨α * M * (α * M), fun x => by
      rw [abs_mul]; exact mul_le_mul (b1 a x) (b1 b x) (abs_nonneg _) (mul_nonneg h.α_nonneg hM)⟩
    ((m1 a).mul (m1 b))
  have e : ∀ x, psi w α R 0 x * (phi1 α R a x * phi1 α R b x - phi2 α R a b x) =
      psi w α R 0 x * (phi1 α R a x * phi1 α R b x) - psi w α R 0 x * phi2 α R a b x :=
    fun x => by ring
  simp_rw [e]
  rw [integral_sub i3 i2]
  unfold avg
  field_simp
  ring

end Eng

end YMFlow.M1.Hessian
