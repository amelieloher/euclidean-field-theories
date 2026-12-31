module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-!
# Normalized parameter integrals for SpinOutputRegular

Paper 1, L5212–L5218. The parameter derivative falls on the density of a bounded
measurable test.
-/

public section

open MeasureTheory

namespace SigmaModel.SpinOutput

theorem integral_jet {X P E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (U : Set P) (hU : IsOpen U)
    (F : P → X → E) (B : X → ℝ) (hB : Integrable B μ)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hs : ∀ z, ContDiffOn ℝ 1 (F · z) U)
    (hb : ∀ x ∈ U, ∀ z, ‖F x z‖ ≤ B z ∧ ‖fderiv ℝ (F · z) x‖ ≤ B z) :
    ContDiffOn ℝ 1 (fun x => ∫ z, F x z ∂μ) U ∧
    ∀ x ∈ U, Integrable (fun z => fderiv ℝ (F · z) x) μ ∧
      HasFDerivAt (fun x => ∫ z, F x z ∂μ) (∫ z, fderiv ℝ (F · z) x ∂μ) x := by
  have hs' : ∀ᵐ z ∂μ, ContDiffOn ℝ 1 (F · z) U :=
    Filter.Eventually.of_forall hs
  have hj := Bg.IteratedFDerivMeasurable.proof μ 1 U F hU hm hs'
  have hb' : ∀ᵐ z ∂μ, ContDiffOn ℝ 1 (F · z) U ∧
      ∀ y ∈ U, ∀ j ≤ (1 : ℕ), ‖iteratedFDeriv ℝ j (F · z) y‖ ≤ B z := by
    refine Filter.Eventually.of_forall fun z => ⟨hs z, fun y hy j hj => ?_⟩
    interval_cases j
    · simpa only [norm_iteratedFDeriv_zero] using (hb y hy z).1
    · simpa only [norm_iteratedFDeriv_one] using (hb y hy z).2
  obtain ⟨hi, -⟩ := Bg.ParametricIntegralJet.proof μ 1 U F B hU hB hj hb'
  refine ⟨hi, fun x hx => ?_⟩
  have hu := hU.mem_nhds hx
  have hm' : AEStronglyMeasurable (fun z => fderiv ℝ (F · z) x) μ := by
    have he (z : X) : continuousMultilinearCurryFin1 ℝ P E
        (iteratedFDeriv ℝ 1 (F · z) x) = fderiv ℝ (F · z) x := by
      ext v
      simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    simpa only [he] using
      (continuousMultilinearCurryFin1 ℝ P E).continuous.comp_aestronglyMeasurable
        (hj x hx 1 le_rfl)
  have hI : Integrable (fun z => fderiv ℝ (F · z) x) μ :=
    hB.mono' hm' (Filter.Eventually.of_forall fun z => (hb x hx z).2)
  refine ⟨hI, hasFDerivAt_integral_of_dominated_of_fderiv_le hu
    (Filter.eventually_of_mem hu hm)
    (hB.mono' (hm x hx) (Filter.Eventually.of_forall fun z => (hb x hx z).1))
    hm' (Filter.Eventually.of_forall fun z y hy => (hb y hy z).2) hB ?_⟩
  exact Filter.Eventually.of_forall fun z y hy =>
    ((hs z).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num) |>.hasFDerivAt

/-- A normalized average of a bounded measurable source is C¹ in the density parameter. -/
theorem normalized_integral_cOne {X P E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [NeZero μ] (U : Set P) (hU : IsOpen U)
    (ρ : P → X → ℝ) (B : X → ℝ) (hB : Integrable B μ)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (ρ x) μ)
    (hs : ∀ z, ContDiffOn ℝ 1 (ρ · z) U)
    (hb : ∀ x ∈ U, ∀ z, 0 < ρ x z ∧ ρ x z ≤ B z ∧ ‖fderiv ℝ (ρ · z) x‖ ≤ B z)
    (F : X → E) (hF : AEStronglyMeasurable F μ) {M : ℝ}
    (hbound : ∀ z, ‖F z‖ ≤ M) :
    let Z := fun x => ∫ z, ρ x z ∂μ
    let N := fun x => ∫ z, ρ x z • F z ∂μ
    ContDiffOn ℝ 1 (fun x => (Z x)⁻¹ • N x) U ∧
      ∀ x ∈ U, 0 < Z x ∧ ‖(Z x)⁻¹ • N x‖ ≤ M := by
  intro Z N
  have hρ (x : P) (hx : x ∈ U) (z : X) : ‖ρ x z‖ ≤ B z := by
    rw [Real.norm_of_nonneg (hb x hx z).1.le]
    exact (hb x hx z).2.1
  have hZ := integral_jet μ U hU ρ B hB hm hs
    (fun x hx z => ⟨hρ x hx z, (hb x hx z).2.2⟩)
  have hn (x : P) (hx : x ∈ U) (z : X) :
      ‖ρ x z • F z‖ ≤ B z * M := by
    rw [norm_smul]
    exact mul_le_mul (hρ x hx z) (hbound z) (norm_nonneg _) ((norm_nonneg _).trans (hρ x hx z))
  have hN := integral_jet μ U hU (fun x z => ρ x z • F z) (fun z => B z * M)
    (hB.mul_const M) (fun x hx => (hm x hx).smul hF)
    (fun z => (hs z).smul contDiffOn_const) (fun x hx z => ⟨hn x hx z, by
      rw [(((hs z).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
        |>.hasFDerivAt.smul_const (F z)).fderiv]
      calc
        _ ≤ ‖fderiv ℝ (ρ · z) x‖ * ‖F z‖ := (ContinuousLinearMap.norm_smulRight_apply _ _).le
        _ ≤ B z * M := mul_le_mul (hb x hx z).2.2 (hbound z) (norm_nonneg _)
          ((norm_nonneg _).trans (hρ x hx z))⟩)
  have hZint (x : P) (hx : x ∈ U) : Integrable (ρ x) μ :=
    hB.mono' (hm x hx) (Filter.Eventually.of_forall (hρ x hx))
  have hpos (x : P) (hx : x ∈ U) : 0 < Z x := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (hb x hx z).1.le) (hZint x hx)).2
    have hsup : Function.support (ρ x) = Set.univ :=
      Set.eq_univ_of_forall fun z => (hb x hx z).1.ne'
    rw [hsup]
    exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
  refine ⟨(hZ.1.inv fun x hx => (hpos x hx).ne').smul hN.1, fun x hx => ⟨hpos x hx, ?_⟩⟩
  have hNint : Integrable (fun z => ρ x z • F z) μ :=
    (hB.mul_const M).mono' ((hm x hx).smul hF) (Filter.Eventually.of_forall (hn x hx))
  have hv : ‖N x‖ ≤ Z x * M := calc
    _ ≤ ∫ z, ‖ρ x z • F z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ρ x z * M ∂μ := integral_mono_ae hNint.norm ((hZint x hx).mul_const M)
        (Filter.Eventually.of_forall fun z => by
          change ‖ρ x z • F z‖ ≤ ρ x z * M
          rw [norm_smul, Real.norm_of_nonneg (hb x hx z).1.le]
          exact mul_le_mul_of_nonneg_left (hbound z) (hb x hx z).1.le)
    _ = _ := integral_mul_const _ _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos x hx).le)]
  exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (hpos x hx).le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ (hpos x hx).ne', one_mul])

/-- Differentiation of a normalized density with a bounded measurable test. -/
theorem normalized_integral_derivative_le {X P E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (U : Set P) (hU : IsOpen U)
    (ρ : P → X → ℝ) (B : X → ℝ) (hB : Integrable B μ)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (ρ x) μ)
    (hs : ∀ z, ContDiffOn ℝ 1 (ρ · z) U)
    (hb : ∀ x ∈ U, ∀ z, 0 < ρ x z ∧ ρ x z ≤ B z ∧ ‖fderiv ℝ (ρ · z) x‖ ≤ B z)
    (F : X → E) (hF : AEStronglyMeasurable F μ) {M : ℝ}
    (_hM : 0 ≤ M) (hbound : ∀ z, ‖F z‖ ≤ M)
    (x : P) (hx : x ∈ U) :
    let Z := fun x => ∫ z, ρ x z ∂μ
    let N := fun x => ∫ z, ρ x z • F z ∂μ
    let Q := fun x => (Z x)⁻¹ • N x
    0 < Z x → ‖Q x‖ ≤ M →
    ‖fderiv ℝ Q x‖ ≤ 2 * M * (Z x)⁻¹ * ∫ z, ‖fderiv ℝ (ρ · z) x‖ ∂μ := by
  intro Z N Q hZpos hQ
  have hρ (w : P) (hw : w ∈ U) (z : X) : ‖ρ w z‖ ≤ B z := by
    rw [Real.norm_of_nonneg (hb w hw z).1.le]
    exact (hb w hw z).2.1
  have hZ := integral_jet μ U hU ρ B hB hm hs
    (fun w hw z => ⟨hρ w hw z, (hb w hw z).2.2⟩)
  have hn (w : P) (hw : w ∈ U) (z : X) : ‖ρ w z • F z‖ ≤ B z * M := by
    rw [norm_smul]
    exact mul_le_mul (hρ w hw z) (hbound z) (norm_nonneg _) ((norm_nonneg _).trans (hρ w hw z))
  have hpoint (w : P) (hw : w ∈ U) (z : X) :
      fderiv ℝ (fun w => ρ w z • F z) w = (fderiv ℝ (ρ · z) w).smulRight (F z) :=
    (((hs z).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)
      |>.hasFDerivAt.smul_const (F z)).fderiv
  have hN := integral_jet μ U hU (fun w z => ρ w z • F z) (fun z => B z * M)
    (hB.mul_const M) (fun w hw => (hm w hw).smul hF)
    (fun z => (hs z).smul contDiffOn_const) (fun w hw z => ⟨hn w hw z, by
      rw [hpoint w hw z, ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hb w hw z).2.2 (hbound z) (norm_nonneg _)
        ((norm_nonneg _).trans (hρ w hw z))⟩)
  let z' := ∫ z, fderiv ℝ (ρ · z) x ∂μ
  let n' := ∫ z, fderiv ℝ (fun w => ρ w z • F z) x ∂μ
  have hdZ : HasFDerivAt Z z' x := (hZ.2 x hx).2
  have hdN : HasFDerivAt N n' x := (hN.2 x hx).2
  have hZ' : ‖z'‖ ≤ ∫ z, ‖fderiv ℝ (ρ · z) x‖ ∂μ :=
    norm_integral_le_integral_norm _
  have hN' : ‖n'‖ ≤ M * ∫ z, ‖fderiv ℝ (ρ · z) x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono (hN.2 x hx).1.norm ((hZ.2 x hx).1.norm.const_mul M)
    intro z
    change ‖fderiv ℝ (fun w => ρ w z • F z) x‖ ≤ M * ‖fderiv ℝ (ρ · z) x‖
    rw [hpoint x hx z, ContinuousLinearMap.norm_smulRight_apply, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound z) (norm_nonneg _)
  have hInv := (hasFDerivAt_inv' (𝕜 := ℝ) hZpos.ne').comp x hdZ
  have hInv' : HasFDerivAt (fun w => (Z w)⁻¹) (-(Z x)⁻¹ ^ 2 • z') x := by
    have he : -(Z x)⁻¹ ^ 2 • z' =
        (-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (Z x)⁻¹) (Z x)⁻¹).comp z' := by
      apply ContinuousLinearMap.ext
      intro v
      simp [pow_two, mul_assoc, mul_comm]
    rw [he]
    exact hInv
  have hdiff := (hInv'.smul hdN).fderiv
  change fderiv ℝ Q x = _ at hdiff
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hZpos.le), Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hnval : ‖N x‖ ≤ Z x * M := by
    change ‖(Z x)⁻¹ • N x‖ ≤ M at hQ
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZpos.le), ← div_eq_inv_mul] at hQ
    exact (div_le_iff₀ hZpos).mp hQ |>.trans_eq (mul_comm M _)
  calc
    _ ≤ (Z x)⁻¹ * (M * ∫ z, ‖fderiv ℝ (ρ · z) x‖ ∂μ) +
        ((Z x)⁻¹ ^ 2 * (∫ z, ‖fderiv ℝ (ρ · z) x‖ ∂μ)) * (Z x * M) := by
      gcongr
    _ = _ := by field_simp; ring

end SigmaModel.SpinOutput
