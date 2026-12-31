module

public import KPZ.Statements.Foundations.Adapted
import KPZ.Proofs.Foundations.Flow.Adapted.IntegralMoments
import KPZ.Proofs.Foundations.Flow.Adapted.WeightMoments
import KPZ.Proofs.Foundations.Measurability.Weight

/-!
# Moments of tests and masses of path laws

Apply the Gaussian bounds for each tuple and integrate against the path law.
For a probability law, the mass is positive almost surely and its reciprocal
is bounded by the integral of the reciprocal weight.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {p C : ℝ}

private theorem moment_integral_increment {A : Type*} [MeasurableSpace A]
    {Λ : Measure A} [IsFiniteMeasure Λ] {f g : A × Ω → ℝ} {B : ℝ≥0∞}
    (hp : 1 ≤ p) (hC : ENNReal.ofReal C < ∞) (hf : Measurable f) (hg : Measurable g)
    (ht : ∀ x, eLpNorm (fun ω => f (x, ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C)
    (hs : ∀ x, eLpNorm (fun ω => g (x, ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C)
    (hΔ : ∀ x, eLpNorm (fun ω => f (x, ω) - g (x, ω)) (ENNReal.ofReal p) P ≤ B) :
    eLpNorm (fun ω => (∫ x, f (x, ω) ∂Λ) - ∫ x, g (x, ω) ∂Λ) (ENNReal.ofReal p) P ≤
      B * Λ univ := by
  have hfi : Integrable f (Λ.prod P) := Adapted.integrable_prod_of_uniform hp hC hf ht
  have hgi : Integrable g (Λ.prod P) := Adapted.integrable_prod_of_uniform hp hC hg hs
  have he : (fun ω => (∫ x, f (x, ω) ∂Λ) - ∫ x, g (x, ω) ∂Λ) =ᵐ[P]
      fun ω => ∫ x, f (x, ω) - g (x, ω) ∂Λ := by
    filter_upwards [hfi.prod_left_ae, hgi.prod_left_ae] with ω h₁ h₂
    exact (integral_sub h₁ h₂).symm
  rw [eLpNorm_congr_ae he]
  exact Adapted.eLpNorm_integral_le_uniform hp (hf.sub hg) hΔ

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_mul_test_le {G f : Ω → ℝ} (hf : Measurable f) (hGm : Measurable G)
    (hG : ∀ ω, |G ω| ≤ 1) :
    eLpNorm (fun ω => G ω * f ω) (ENNReal.ofReal p) P ≤ eLpNorm f (ENNReal.ofReal p) P := by
  apply eLpNorm_mono (hGm.mul hf).aestronglyMeasurable
  intro ω
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hG ω)

private theorem test_moment_bounds {A : Type*} [MeasurableSpace A]
    {Λ : Measure A} [IsFiniteMeasure Λ] {f g : A × Ω → ℝ} {B : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : Measurable f) (hg : Measurable g)
    (ht : ∀ x, eLpNorm (fun ω => f (x, ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C)
    (hs : ∀ x, eLpNorm (fun ω => g (x, ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C)
    (hΔ : ∀ x, eLpNorm (fun ω => f (x, ω) - g (x, ω)) (ENNReal.ofReal p) P ≤ B)
    {G : A → ℝ} (hGm : Measurable G) (hG : ∀ x, |G x| ≤ 1) :
    eLpNorm (fun ω => ∫ x, G x * f (x, ω) ∂Λ) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal C * Λ univ ∧
    eLpNorm (fun ω => (∫ x, G x * f (x, ω) ∂Λ) - ∫ x, G x * g (x, ω) ∂Λ)
        (ENNReal.ofReal p) P ≤ B * Λ univ := by
  have hG' : Measurable (fun q : A × Ω => G q.1) := hGm.comp measurable_fst
  have ht' (x : A) : eLpNorm (fun ω => G x * f (x, ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C :=
    (eLpNorm_mul_test_le (hf.comp (measurable_const.prodMk measurable_id))
      measurable_const (fun _ => hG x)).trans (ht x)
  have hs' (x : A) : eLpNorm (fun ω => G x * g (x, ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C :=
    (eLpNorm_mul_test_le (hg.comp (measurable_const.prodMk measurable_id))
      measurable_const (fun _ => hG x)).trans (hs x)
  have hΔ' (x : A) : eLpNorm (fun ω => G x * f (x, ω) - G x * g (x, ω)) (ENNReal.ofReal p) P ≤ B := by
    simp_rw [← mul_sub]
    exact (eLpNorm_mul_test_le ((hf.sub hg).comp (measurable_const.prodMk measurable_id))
      measurable_const (fun _ => hG x)).trans (hΔ x)
  exact ⟨Adapted.eLpNorm_integral_le_uniform hp (hG'.mul hf) ht',
    moment_integral_increment hp ENNReal.ofReal_lt_top (hG'.mul hf) (hG'.mul hg) ht' hs' hΔ'⟩

private theorem inv_integral_le_integral_inv {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {f : A → ℝ} (hf : ∀ x, 0 < f x)
    (hi : Integrable f μ) (hj : Integrable (fun x => (f x)⁻¹) μ) :
    0 < (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ)⁻¹ ≤ ∫ x, (f x)⁻¹ ∂μ := by
  let m := ∫ x, f x ∂μ
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hf x).le) hi).2
    have he : Function.support f = univ := eq_univ_of_forall (fun x => (hf x).ne')
    rw [he, measure_univ]
    exact zero_lt_one
  refine ⟨hm, ?_⟩
  have ht (x : A) : 2 / m - f x / m ^ 2 ≤ (f x)⁻¹ := by
    rw [← one_div, le_div_iff₀ (hf x)]
    have he : ((2 / m - f x / m ^ 2) * f x) * m ^ 2 ≤ 1 * m ^ 2 := by
      field_simp
      nlinarith only [sq_nonneg (f x - m)]
    exact le_of_mul_le_mul_right he (by positivity)
  have hb := integral_mono ((integrable_const (2 / m)).sub (hi.div_const (m ^ 2))) hj ht
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (integrable_const _) (hi.div_const _), integral_const, integral_div,
    probReal_univ, one_smul] at hb
  change 2 / m - m / m ^ 2 ≤ _ at hb
  have he : 2 / m - m / m ^ 2 = m⁻¹ := by
    field_simp
    norm_num
  rw [he] at hb
  exact hb

private theorem mass_moment_bounds {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {f g : A × Ω → ℝ} {B : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : Measurable f) (hg : Measurable g) (hfpos : ∀ q, 0 < f q)
    (ht : ∀ x, eLpNorm (fun ω => f (x, ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C)
    (hs : ∀ x, eLpNorm (fun ω => g (x, ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C)
    (hinv : ∀ x, eLpNorm (fun ω => (f (x, ω))⁻¹) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C)
    (hΔ : ∀ x, eLpNorm (fun ω => f (x, ω) - g (x, ω)) (ENNReal.ofReal p) P ≤ B) :
    (∀ᵐ ω ∂P, 0 < ∫ x, f (x, ω) ∂μ) ∧
    eLpNorm (fun ω => ∫ x, f (x, ω) ∂μ) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
    eLpNorm (fun ω => (∫ x, f (x, ω) ∂μ)⁻¹) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
    eLpNorm (fun ω => (∫ x, f (x, ω) ∂μ) - ∫ x, g (x, ω) ∂μ) (ENNReal.ofReal p) P ≤ B := by
  have hi : Integrable f (μ.prod P) :=
    Adapted.integrable_prod_of_uniform hp ENNReal.ofReal_lt_top hf ht
  have hj : Integrable (fun q => (f q)⁻¹) (μ.prod P) :=
    Adapted.integrable_prod_of_uniform hp ENNReal.ofReal_lt_top hf.inv hinv
  have ha : ∀ᵐ ω ∂P, 0 < (∫ x, f (x, ω) ∂μ) ∧
      (∫ x, f (x, ω) ∂μ)⁻¹ ≤ ∫ x, (f (x, ω))⁻¹ ∂μ := by
    filter_upwards [hi.prod_left_ae, hj.prod_left_ae] with ω h₁ h₂
    exact inv_integral_le_integral_inv (fun x => hfpos (x, ω)) h₁ h₂
  have hm := (hf.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable.inv
  refine ⟨ha.mono fun _ h => h.1, ?_, ?_, ?_⟩
  · simpa only [measure_univ, mul_one] using Adapted.eLpNorm_integral_le_uniform hp hf ht (Λ := μ)
  · refine (eLpNorm_mono_ae_real (g := fun ω => ∫ x, (f (x, ω))⁻¹ ∂μ)
      hm.aestronglyMeasurable (ha.mono fun _ h => ?_)).trans ?_
    · rw [Pi.inv_apply, Real.norm_of_nonneg (inv_nonneg.mpr h.1.le)]
      exact h.2
    · simpa only [measure_univ, mul_one] using
        Adapted.eLpNorm_integral_le_uniform (f := fun q => (f q)⁻¹) hp hf.inv hinv (Λ := μ)
  · simpa only [measure_univ, mul_one] using
      moment_integral_increment hp ENNReal.ofReal_lt_top hf hg ht hs hΔ (Λ := μ)

private theorem measurable_tuple_weight {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    (n : ℕ) (t : ℝ) :
    Measurable (fun q : (Fin n → Path) × Ω => ∏ i, weight η d v ξ (Icc 0 t) (q.1 i) q.2) := by
  have hw : Measurable (fun q : Path × Ω => weight η d v ξ (Icc 0 t) q.1 q.2) :=
    Measurability.measurable_weight η hd hv hl hξ measurableSet_Icc (Metric.isBounded_Icc _ _)
  apply Finset.measurable_prod
  intro i _
  have hi : Measurable (fun q : (Fin n → Path) × Ω => (q.1 i, q.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun q : Path × Ω => weight η d v ξ (Icc 0 t) q.1 q.2) ∘
    fun q : (Fin n → Path) × Ω => (q.1 i, q.2))
  exact hw.comp hi

public theorem pathFunctionalMoments : PathFunctionalMoments.Stmt := by
  intro η d v l hd hv hdl n p T hp _
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨C, _, hC⟩ := Adapted.uniform_product_weight_moments (η := η) hd hv hl (n + 1) hp
  refine ⟨C, ?_⟩
  intro Ω _ P _ ξ hξ s t hs hst htT
  have hCt := hC P ξ hξ (Nat.le_succ n)
  have hC1 := hC P ξ hξ (Nat.succ_le_succ (Nat.zero_le n))
  constructor
  · intro Λ _ G hGm hG
    let f (r : ℝ) (q : (Fin n → Path) × Ω) := ∏ i, weight η d v ξ (Icc 0 r) (q.1 i) q.2
    have hf (r : ℝ) : Measurable (f r) :=
      measurable_tuple_weight hd hv hl hξ.measurable_uncurry n r
    exact test_moment_bounds hp (hf t) (hf s)
      (fun X => (hCt X hs hst htT).1)
      (fun X => (hCt X hs le_rfl (hst.trans htT)).1)
      (fun X => (hCt X hs hst htT).2.2) hGm hG
  · intro μ hμ
    let : IsProbabilityMeasure μ := hμ
    let f (r : ℝ) (q : Path × Ω) := weight η d v ξ (Icc 0 r) q.1 q.2
    have hf (r : ℝ) : Measurable (f r) :=
      Measurability.measurable_weight η hd hv hl hξ.measurable_uncurry measurableSet_Icc (Metric.isBounded_Icc _ _)
    have hsingle (X : Path) (r : ℝ) (ω : Ω) :
        (∏ i : Fin 1, weight η d v ξ (Icc 0 r) ((fun _ : Fin 1 => X) i) ω) = f r (X, ω) :=
      Fin.prod_univ_one _
    refine mass_moment_bounds hp (hf t) (hf s) (fun q => Real.exp_pos _) ?_ ?_ ?_ ?_
    · intro X
      simpa only [hsingle] using (hC1 (fun _ => X) hs hst htT).1
    · intro X
      simpa only [hsingle] using (hC1 (fun _ => X) hs le_rfl (hst.trans htT)).1
    · intro X
      simpa only [hsingle] using (hC1 (fun _ => X) hs hst htT).2.1
    · intro X
      simpa only [hsingle] using (hC1 (fun _ => X) hs hst htT).2.2

end KPZ.Foundations
