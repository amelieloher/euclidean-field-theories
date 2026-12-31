module

public import KPZ.Statements.Weak.TwoPointsSteps
import KPZ.Proofs.Weak.TwoPoints.Tests
import KPZ.Proofs.Sec07.Tests.Cell
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Paper 1, Remark 6.7, step 1: the law `p^l_1(x) dx` on the cell

`cellLaw l` is the probability `m = p^l_1(x) dx` on the fundamental cell. The measures of
`TwoPoints.FixedCutoff.Stmt` with a density on the fundamental square are projected, and their
test integrals are integrals against `m ⊗ m`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {l : ℝ≥0∞}

/-- The probability `m = p^l_1(x) dx` on the fundamental cell. -/
def cellLaw (l : ℝ≥0∞) : Measure Plane :=
  (volume.restrict (cell l)).withDensity fun x => ENNReal.ofReal (periodize l (heatKernel 1) x)

theorem P1_nonneg (hl : 1 ≤ l) (hlt : l < ⊤) (x : Plane) : 0 ≤ periodize l (heatKernel 1) x :=
  (freeHeat_periodized_pos (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
    one_pos x).le

theorem measurable_P1' : Measurable (periodize l (heatKernel 1)) :=
  (Foundations.Killing.measurable_periodized_heat l).comp (measurable_const.prodMk measurable_id)

theorem isProbabilityMeasure_cellLaw (hl : 1 ≤ l) (hlt : l < ⊤) :
    IsProbabilityMeasure (cellLaw l) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hi : IntegrableOn (periodize l (heatKernel 1)) (cell l) :=
    Integrable.of_integral_ne_zero (by
      rw [NormalizedTest.kernel_cell_mass hl0 hlt]; exact one_ne_zero)
  refine ⟨?_⟩
  rw [cellLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (P1_nonneg hl hlt)),
    NormalizedTest.kernel_cell_mass hl0 hlt, ENNReal.ofReal_one]

theorem integral_cellLaw (hl : 1 ≤ l) (hlt : l < ⊤) (g : Plane → ℝ) :
    ∫ x, g x ∂cellLaw l = ∫ x in cell l, periodize l (heatKernel 1) x * g x := by
  rw [cellLaw, integral_withDensity_eq_integral_toReal_smul measurable_P1'.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (P1_nonneg hl hlt x), smul_eq_mul]

theorem integral_cellLaw_prod (hl : 1 ≤ l) (hlt : l < ⊤) (G : Plane × Plane → ℝ) :
    ∫ p, G p ∂(cellLaw l).prod (cellLaw l) =
      ∫ p, periodize l (heatKernel 1) p.1 * periodize l (heatKernel 1) p.2 * G p
        ∂(volume.restrict (cell l)).prod (volume.restrict (cell l)) := by
  have hm := (measurable_P1' (l := l)).ennreal_ofReal
  have hm2 : Measurable fun z : Plane × Plane => ENNReal.ofReal (periodize l (heatKernel 1) z.1) *
      ENNReal.ofReal (periodize l (heatKernel 1) z.2) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  rw [cellLaw, prod_withDensity hm hm, integral_withDensity_eq_integral_toReal_smul hm2
    (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P1_nonneg hl hlt _), smul_eq_mul]

theorem volume_restrict_twoPointsCell :
    volume.restrict (twoPointsCell l) = Measure.pi fun _ : Fin 2 => volume.restrict (cell l) := by
  rw [twoPointsCell, MeasureTheory.volume_pi, Measure.restrict_pi_pi]

theorem vec_eta (X : Fin 2 → Plane) : ![X 0, X 1] = X := by
  funext i; fin_cases i <;> rfl

theorem integral_twoPointsCell (F : (Fin 2 → Plane) → ℝ) :
    ∫ X in twoPointsCell l, F X =
      ∫ p, F ![p.1, p.2] ∂(volume.restrict (cell l)).prod (volume.restrict (cell l)) := by
  rw [volume_restrict_twoPointsCell, ← (measurePreserving_piFinTwo
    (fun _ : Fin 2 => volume.restrict (cell l))).integral_comp'
    (fun p : Plane × Plane => F ![p.1, p.2])]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [MeasurableEquiv.piFinTwo_apply, vec_eta]

/-- `∫ f d(μ.withDensityᵥ g) = ∫ g f dμ` for bounded measurable `f`. -/
theorem integrateSigned_withDensityᵥ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    integrateSigned (μ.withDensityᵥ g) f = ∫ x, g x * f x ∂μ := by
  have := isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal hg.neg.hasFiniteIntegral
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg]
  rw [show integrateSigned ((μ.withDensity fun x => ENNReal.ofReal (g x)).toSignedMeasure -
      (μ.withDensity fun x => ENNReal.ofReal (-g x)).toSignedMeasure) f =
      integrateSigned (μ.withDensity fun x => ENNReal.ofReal (g x)).toSignedMeasure f -
      integrateSigned (μ.withDensity fun x => ENNReal.ofReal (-g x)).toSignedMeasure f from
    VectorMeasure.integral_sub_vectorMeasure (OneStep.signedIntegrable_bdd _ hf hM)
      (OneStep.signedIntegrable_bdd _ hf hM)]
  rw [integrateSigned_toSignedMeasure, integrateSigned_toSignedMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ (f := fun x => ENNReal.ofReal (-g x))
      hg.neg.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hb (x : α) (s : ℝ) (hs : |s| ≤ |g x|) : ‖s * f x‖ ≤ |g x| * M := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hs (hM x) (abs_nonneg _) (abs_nonneg _)
  have hp (x : α) : |max (g x) 0| ≤ |g x| := by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hn (x : α) : |max (-g x) 0| ≤ |g x| := by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have i1 : Integrable (fun x => (ENNReal.ofReal (g x)).toReal • f x) μ :=
    (hg.abs.mul_const M).mono' ((hg.aemeasurable.ennreal_ofReal.ennreal_toReal).smul
      hf.aemeasurable).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [ENNReal.toReal_ofReal', smul_eq_mul]
        exact hb x _ (hp x))
  have i2 : Integrable (fun x => (ENNReal.ofReal (-g x)).toReal • f x) μ :=
    (hg.abs.mul_const M).mono' ((hg.neg.aemeasurable.ennreal_ofReal.ennreal_toReal).smul
      hf.aemeasurable).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [ENNReal.toReal_ofReal', smul_eq_mul]
        exact hb x _ (hn x))
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  rcases le_total 0 (g x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- A point of the fundamental square is its own representative. -/
theorem projectPositions_of_mem (hl : 1 ≤ l) (hlt : l < ⊤) {X : Fin 2 → Plane}
    (hX : X ∈ twoPointsCell l) : projectPositions l X = X := by
  have hL : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  funext i
  have hi : X i ∈ cell l := hX i (mem_univ i)
  have he := TwoPoints.torusRepresentative_of_mem hL (x := X i) fun j => by
    have := hi j
    rwa [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff hL] at this
  rw [ENNReal.ofReal_toReal hlt.ne] at he
  exact he

/-- A measure with a density on the fundamental square is projected. -/
theorem isProjected_withDensityᵥ (hl : 1 ≤ l) (hlt : l < ⊤) {g : (Fin 2 → Plane) → ℝ}
    (hg : Integrable g (volume.restrict (twoPointsCell l))) :
    IsProjectedMeasure l ((volume.restrict (twoPointsCell l)).withDensityᵥ g) := by
  have hπ : Measurable (projectPositions l : (Fin 2 → Plane) → (Fin 2 → Plane)) :=
    (Foundations.projectedPositionVariation.1 l hl hlt 2).1
  have hC : MeasurableSet (twoPointsCell l) :=
    MeasurableSet.univ_pi fun _ => KPZ.Maps.measurableSet_cell l
  unfold IsProjectedMeasure
  ext S hS
  rw [VectorMeasure.map_apply _ hπ hS, withDensityᵥ_apply hg (hπ hS), withDensityᵥ_apply hg hS,
    Measure.restrict_restrict (hπ hS), Measure.restrict_restrict hS]
  congr 2
  ext X
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [mem_preimage, projectPositions_of_mem hl hlt h2] at h1; exact h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [mem_preimage, projectPositions_of_mem hl hlt h2]; exact h1, h2⟩

end KPZ.Weak.TwoPoints.FixedCutoff
