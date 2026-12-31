module

public import SigmaModel.Proofs.Spin.Grouped.Weak
public import SigmaModel.Proofs.Spin.Grouped.Derivative
public import SigmaModel.Proofs.Spin.Grouped.Lp

/-! Scalar projection of a tensor defect and its weak field, L3560 and L3593. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.SpinGrouped

open Bg

theorem project_weak {G : Type} [Fintype G] {n l : ℕ}
    {μ : Measure (Config G n)} (F err : Config G n → Tensor n l)
    (U : Config G n → SpinTensorField G n l) (E : Tensor n l)
    (h : ∀ j, SpinWeakDivergence μ (fun q y => U q y j)
      (fun q => F q j - err q j)) :
    SpinWeakDivergence μ (fun q y => spinFieldProject (U q) E y)
      (fun q => inner ℝ (F q) E - inner ℝ (err q) E) := by
  have hs := SpinWeakDivergence.sum Finset.univ (fun j _ => (h j).smul (E j))
  convert hs using 1
  · ext q y
    simp [spinFieldProject, Finset.sum_apply]
  · ext q
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Finset.sum_sub_distrib, mul_sub]

theorem project_continuous_derivative {G V : Type} [Fintype G] [TopologicalSpace V]
    {n l : ℕ} (F : (G → Amb n) → Tensor n l) (hF : SpinCOne F)
    (Q E : V → Tensor n l) (hE : Continuous E) :
    Continuous (fun q : Config G n × V =>
      fderiv ℝ (fun v => inner ℝ (F v - Q q.2) (E q.2)) (ambientConfig q.1)) := by
  have hEq (q : Config G n × V) :
      fderiv ℝ (fun v => inner ℝ (F v - Q q.2) (E q.2)) (ambientConfig q.1) =
        (innerSL ℝ (E q.2)).comp (fderiv ℝ F (ambientConfig q.1)) := by
    have h := (cOne_diff hF q.1).hasFDerivAt.sub_const (Q q.2)
    have h' := (innerSL ℝ (E q.2)).hasFDerivAt.comp _ h
    have he : (fun v => inner ℝ (F v - Q q.2) (E q.2)) =
        (innerSL ℝ (E q.2)) ∘ (fun v => F v - Q q.2) :=
      funext fun _ => real_inner_comm _ _
    rw [he, h'.fderiv]
  simp_rw [hEq]
  exact ((innerSL ℝ (E := Tensor n l)).continuous.comp (hE.comp continuous_snd)).clm_comp
    ((cOne_fderiv_continuous hF).comp continuous_fst)

theorem project_derivative_apply {G : Type} [Fintype G] {n l : ℕ}
    (F : (G → Amb n) → Tensor n l) (hF : SpinCOne F) (q : Config G n)
    (Q E : Tensor n l) (v : G → Amb n) :
    fderiv ℝ (fun z => inner ℝ (F z - Q) E) (ambientConfig q) v =
      inner ℝ (fderiv ℝ F (ambientConfig q) v) E := by
  have h := (cOne_diff hF q).hasFDerivAt.sub_const Q
  have h' := (innerSL ℝ E).hasFDerivAt.comp _ h
  have he : (fun z => inner ℝ (F z - Q) E) = (innerSL ℝ E) ∘ (fun z => F z - Q) :=
    funext fun _ => real_inner_comm _ _
  rw [he, h'.fderiv, ContinuousLinearMap.comp_apply]
  change inner ℝ E (fderiv ℝ F (ambientConfig q) v) = _
  exact (real_inner_comm E _).symm

theorem project_cOne {G : Type} [Fintype G] {n l : ℕ}
    (F : (G → Amb n) → Tensor n l) (hF : SpinCOne F) (Q E : Tensor n l) :
    SpinCOne (fun v => inner ℝ (F v - Q) E) := by
  obtain ⟨S,hS,hF,hq⟩ := hF
  exact ⟨S,hS,(hF.sub contDiffOn_const).inner ℝ contDiffOn_const,hq⟩

theorem project_field_norm {G : Type} {n l : ℕ} (U : SpinTensorField G n l)
    (E : Tensor n l) (y : G) (C : ℝ) (_hC : 0 ≤ C) (h : ∀ j, ‖U y j‖ ≤ C) :
    ‖spinFieldProject U E y‖ ≤ Fintype.card (Fin l → Fin n) * C * ‖E‖ := by
  unfold spinFieldProject
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin l → Fin n, ‖E‖ * C := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le _ _) (h j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_comm, mul_left_comm, mul_assoc]

theorem project_field_sub {G : Type} {n l : ℕ} (U : SpinTensorField G n l)
    (E Z : Tensor n l) (y : G) :
    spinFieldProject U E y - spinFieldProject U Z y = spinFieldProject U (E-Z) y := by
  simp only [spinFieldProject, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem project_field_measurable {Ω G : Type} [MeasurableSpace Ω] [Fintype G] {n l : ℕ}
    (U : Ω → SpinTensorField G n l) (E : Ω → Tensor n l)
    (hU : StronglyMeasurable U) (hE : StronglyMeasurable E) :
    StronglyMeasurable (fun q y => spinFieldProject (U q) (E q) y) := by
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro y
  unfold spinFieldProject
  apply Finset.measurable_sum
  intro j _
  have hj : Measurable (fun q => E q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hE.measurable
  exact hj.smul ((measurable_pi_apply j).comp ((measurable_pi_apply y).comp hU.measurable))

theorem lp_project_field {Ω G : Type} [MeasurableSpace Ω] [Fintype G] {n l : ℕ}
    {μ : Measure Ω} {p : ℝ≥0} (U : Ω → SpinTensorField G n l) (E : Ω → Tensor n l)
    (hU : StronglyMeasurable U) (y : G) (C H : ℝ)
    (hC : 0 ≤ C) (h : ∀ q j, ‖U q y j‖ ≤ C) (hE : SpinLpLe μ p E H) :
    SpinLpLe μ p (fun q => spinFieldProject (U q) (E q) y)
      (Fintype.card (Fin l → Fin n) * C * H) := by
  refine lp_mono (g := fun q => (Fintype.card (Fin l → Fin n) : ℝ) * C * ‖E q‖)
    (((measurable_pi_apply y).comp
      (project_field_measurable U E hU hE.1).measurable).stronglyMeasurable) ?_ ?_
  · exact SpinPredictionBounds.lp_scale (by positivity) (lp_norm hE)
  · intro q
    exact project_field_norm (U q) (E q) y C hC (h q)

theorem project_derivative_diff_le {G : Type} [Fintype G] [DecidableEq G] {n l : ℕ}
    (F : (G → Amb n) → Tensor n l) (hF : SpinCOne F)
    (q : Config G n) (Q E Z : Tensor n l) (y : G) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ v : Amb n, ‖v‖ ≤ 1 → inner ℝ (q y : Amb n) v = 0 →
      ‖fderiv ℝ F (ambientConfig q) (Pi.single y v)‖ ≤ B) :
    (spinSiteDeriv (fun v => inner ℝ (F v - Q) E) q y).toReal ≤
      (spinSiteDeriv (fun v => inner ℝ (F v) Z) q y).toReal + B * ‖E-Z‖ := by
  apply siteDeriv_le _ _ _ _ (add_nonneg ENNReal.toReal_nonneg (by positivity))
  intro v hv ht
  rw [project_derivative_apply F hF]
  let dF := fderiv ℝ F (ambientConfig q) (Pi.single y v)
  have he : inner ℝ dF E = inner ℝ dF Z + inner ℝ dF (E-Z) := by
    rw [inner_sub_right]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hh := site_value_le (fun v => inner ℝ (F v) Z) q y v hv ht
    have he' := project_derivative_apply F hF q 0 Z (Pi.single y v)
    simp only [sub_zero] at he'
    rw [he'] at hh
    exact hh
  · rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h v hv ht) (norm_nonneg _))

theorem projected_field_lp {Ω G : Type} [MeasurableSpace Ω] [Fintype G] {n l : ℕ}
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (U : Ω → SpinTensorField G n l) (E Z : Ω → Tensor n l)
    (hU : StronglyMeasurable U) (hE : StronglyMeasurable E) (y : G) (C H A : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (h : ∀ q j, ‖U q y j‖ ≤ C)
    (hZ : SpinLpLe μ p (fun q => spinFieldProject (U q) (Z q) y) A)
    (hEZ : SpinLpLe μ p (E-Z) H) :
    SpinLpLe μ p (fun q => spinFieldProject (U q) (E q) y)
      (A + Fintype.card (Fin l → Fin n) * C * H) := by
  have hu := lp_project_field U (E-Z) hU y C H hC h hEZ
  refine lp_mono (((measurable_pi_apply y).comp
    (project_field_measurable U E hU hE).measurable).stronglyMeasurable)
    (lp_norm (SpinPredictionBounds.lp_sub_triangle hp hA (by positivity) hZ hu)) ?_
  intro q
  have he := project_field_sub (U q) (E q) (Z q) y
  change ‖spinFieldProject (U q) (E q) y‖ ≤
    ‖spinFieldProject (U q) (Z q) y + spinFieldProject (U q) (E q - Z q) y‖
  rw [← he]
  simp

theorem projected_derivative_lp {G V : Type} [Fintype G] [DecidableEq G]
    [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V] {n l : ℕ}
    {μ : Measure (Config G n × V)} {p : ℝ≥0} (hp : 1 ≤ p)
    (F : (G → Amb n) → Tensor n l) (hF : SpinCOne F)
    (Q E Z : V → Tensor n l) (hE : Continuous E) (y : G) (B H A : ℝ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (h : ∀ q : Config G n, ∀ v : Amb n, ‖v‖ ≤ 1 → inner ℝ (q y : Amb n) v = 0 →
      ‖fderiv ℝ F (ambientConfig q) (Pi.single y v)‖ ≤ B)
    (hZ : SpinLpLe μ p (fun q => (spinSiteDeriv (fun v => inner ℝ (F v) (Z q.2))
      q.1 y).toReal) A)
    (hEZ : SpinLpLe μ p (fun q => E q.2 - Z q.2) H) :
    SpinLpLe μ p (fun q => (spinSiteDeriv (fun v => inner ℝ (F v - Q q.2) (E q.2))
      q.1 y).toReal) (A+B*H) := by
  have hm := siteDeriv_measurable (fun v t => inner ℝ (F v - Q t) (E t))
    (project_continuous_derivative F hF Q E hE) y
  refine lp_mono hm.stronglyMeasurable
    (SpinPredictionBounds.lp_sub_triangle hp hA (mul_nonneg hB hH) hZ
      (SpinPredictionBounds.lp_scale hB (lp_norm hEZ))) ?_
  intro q
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact project_derivative_diff_le F hF q.1 (Q q.2) (E q.2) (Z q.2) y B hB (h q.1)

end SigmaModel.SpinGrouped

